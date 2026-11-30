-- Prove2me | Theorems.hex_4e.hex_c9.Thm_GlobalTheory_ClosedClass_cen_comm
-- name    : GlobalTheory.ClosedClass.cen_comm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:53:26.900106+00:00
-- url     : https://prove2.me/theorems/4ec95e7f-f40a-5401-8f18-0dfebd33c8e8
-- title:
--   Closed Class: cen comm
-- statement:
--   The Closed Class construction uses the cen comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugacyClassClosed.lean#L85-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalConjugacyClassClosed.lean#L85-L97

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

theorem GlobalTheory.ClosedClass.cen_comm (z : S ⊗[ℚ] F) (y : S ⊗[ℚ] B) : Commute (cen S F B z) y := by sorry
