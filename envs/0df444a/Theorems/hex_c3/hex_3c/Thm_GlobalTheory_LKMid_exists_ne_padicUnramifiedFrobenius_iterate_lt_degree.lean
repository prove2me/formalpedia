-- Prove2me | Theorems.hex_c3.hex_3c.Thm_GlobalTheory_LKMid_exists_ne_padicUnramifiedFrobenius_iterate_lt_degree
-- name    : GlobalTheory.LKMid.exists_ne_padicUnramifiedFrobenius_iterate_lt_degree
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:51:23.466845+00:00
-- url     : https://prove2.me/theorems/c33c580e-672a-5ded-9e8f-633a381b301a
-- title:
--   LKMid: exists ne padic Unramified Frobenius iterate lt degree
-- statement:
--   The LKMid construction uses the exists ne padic Unramified Frobenius iterate lt degree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Hilbert90TensorPadicUnramifiedExtension.lean#L55-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Hilbert90TensorPadicUnramifiedExtension.lean#L55-L63

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_08.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearFixedSpan
import Definitions.hex_87.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobQFixedMemRange
import Definitions.hex_1f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hilbert90TensorPadicUnramifiedExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.LKMid.exists_ne_padicUnramifiedFrobenius_iterate_lt_degree (r : ℕ) (hr : 0 < r) (i : ℕ) (hi0 : 0 < i) (hir : i < r) :
    ∃ y : Qr p r, (⇑(frobQ p r))^[i] y ≠ y := by sorry
