-- Prove2me | Theorems.hex_7a.hex_23.Thm_GlobalTheory_one_tmul_injective_of_isTorsionFree
-- name    : GlobalTheory.one_tmul_injective_of_isTorsionFree
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:57:23.919277+00:00
-- url     : https://prove2.me/theorems/7a235767-572e-430a-a39a-207c648afc83
-- title:
--   Global Theory: one tmul injective of is Torsion Free
-- statement:
--   The Global Theory construction uses the one tmul injective of is Torsion Free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L426-L430
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L426-L430

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
variable {R D : Type*} (K : Type*) [CommRing R] [CommRing D] [Algebra R D] [CommRing K]
  [Algebra R K]
variable {K}
open nonZeroDivisors

theorem GlobalTheory.one_tmul_injective_of_isTorsionFree (K : Type*) [Field K] [IsDomain R] [Algebra R K]
    [IsFractionRing R K] (M : Type*) [AddCommGroup M] [Module R M] [Module.IsTorsionFree R M] :
    Function.Injective fun m : M => (1 : K) ⊗ₜ[R] m := by sorry
