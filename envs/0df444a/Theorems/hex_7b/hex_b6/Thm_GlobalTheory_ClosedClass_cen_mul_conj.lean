-- Prove2me | Theorems.hex_7b.hex_b6.Thm_GlobalTheory_ClosedClass_cen_mul_conj
-- name    : GlobalTheory.ClosedClass.cen_mul_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T21:01:54.434703+00:00
-- url     : https://prove2.me/theorems/7bb65de6-8e1f-431c-83aa-51bef785675c
-- title:
--   Closed Class: cen mul conj
-- statement:
--   The Closed Class construction uses the cen mul conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugacyClassClosed.lean#L165-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugacyClassClosed.lean#L165-L168

import Mathlib
import Definitions.hex_c6.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMemIntV
import Definitions.hex_11.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyEqOfAevalOfLinearIndependent
import Definitions.hex_0c.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThetaDistributionHeisenbergInvariant
import Definitions.hex_32.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRatAlgebraDecompFactorwise
import Definitions.hex_65.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalConjugacyClassClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.ClosedClass
variable (S F B : Type) [Field S] [Algebra ℚ S] [Field F] [Algebra ℚ F] [FiniteDimensional ℚ F] [Ring B]
  [Algebra F B] [Algebra ℚ B] [IsScalarTower ℚ F B] [FiniteDimensional F B]

theorem GlobalTheory.ClosedClass.cen_mul_conj (z : S ⊗[ℚ] F) (g : (S ⊗[ℚ] B)ˣ) (u : S ⊗[ℚ] B) :
    cen S F B z * ((g : S ⊗[ℚ] B) * u * ((g⁻¹ : (S ⊗[ℚ] B)ˣ) : S ⊗[ℚ] B)) =
      (g : S ⊗[ℚ] B) * (cen S F B z * u) * ((g⁻¹ : (S ⊗[ℚ] B)ˣ) : S ⊗[ℚ] B) := by sorry
