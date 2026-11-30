-- Prove2me | Theorems.hex_94.hex_7b.Thm_GlobalTheory_LKMid_tensorMap_padicUnramifiedFrobenius_iterate_tmul
-- name    : GlobalTheory.LKMid.tensorMap_padicUnramifiedFrobenius_iterate_tmul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-30T15:51:22.985705+00:00
-- url     : https://prove2.me/theorems/947b6035-dcab-5fd6-b933-3659a63fce7b
-- title:
--   LKMid: tensor Map padic Unramified Frobenius iterate tmul
-- statement:
--   The LKMid construction uses the tensor Map padic Unramified Frobenius iterate tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Hilbert90TensorPadicUnramifiedExtension.lean#L67-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Hilbert90TensorPadicUnramifiedExtension.lean#L67-L74

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_08.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearFixedSpan
import Definitions.hex_87.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobQFixedMemRange
import Definitions.hex_1f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hilbert90TensorPadicUnramifiedExtension
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map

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
variable (B : Type) [CommRing B] [Algebra ℚ_[p] B]

theorem GlobalTheory.LKMid.tensorMap_padicUnramifiedFrobenius_iterate_tmul (r i : ℕ) (b : B) (y : Qr p r) :
    (⇑(Algebra.TensorProduct.map (AlgHom.id ℚ_[p] B) (frobQ p r)))^[i] (b ⊗ₜ y) =
      b ⊗ₜ (⇑(frobQ p r))^[i] y := by sorry
