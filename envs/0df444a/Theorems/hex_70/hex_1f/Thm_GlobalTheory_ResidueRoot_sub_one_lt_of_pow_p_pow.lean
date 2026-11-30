-- Prove2me | Theorems.hex_70.hex_1f.Thm_GlobalTheory_ResidueRoot_sub_one_lt_of_pow_p_pow
-- name    : GlobalTheory.ResidueRoot.sub_one_lt_of_pow_p_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:14:23.973985+00:00
-- url     : https://prove2.me/theorems/701fbf86-f647-5717-8191-b2b2ae20910c
-- title:
--   Residue Root: sub one lt of pow p pow
-- statement:
--   The Residue Root construction uses the sub one lt of pow p pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMemWpNormSubLtOne.lean#L53-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsMemWpNormSubLtOne.lean#L53-L61

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_53.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPowSubOneNormLtOne
import Definitions.hex_8c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMemWpNormSubLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions
open GlobalTheory GlobalTheory.ResidueRoot
open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.ResidueRoot.sub_one_lt_of_pow_p_pow (k : ℕ) {y : ℂ_[p]} (hy : ‖y‖ ≤ 1) (h : ‖y ^ p ^ k - 1‖ < 1) :
    ‖y - 1‖ < 1 := by sorry
