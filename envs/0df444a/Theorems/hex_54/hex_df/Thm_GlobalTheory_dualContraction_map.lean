-- Prove2me | Theorems.hex_54.hex_df.Thm_GlobalTheory_dualContraction_map
-- name    : GlobalTheory.dualContraction_map
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:20:05.410488+00:00
-- url     : https://prove2.me/theorems/54df2572-273e-54a4-adef-8efe2bf672ce
-- title:
--   Global Theory: dual Contraction map
-- statement:
--   The Global Theory construction uses the dual Contraction map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L59-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L59-L62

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
open CartierDual
variable {R C M M' : Type*} [CommSemiring R] [AddCommMonoid C] [Module R C]
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']

theorem GlobalTheory.dualContraction_map {ρ : M →ₗ[R] M ⊗[R] C} {ρ' : M' →ₗ[R] M' ⊗[R] C} {f : M →ₗ[R] M'}
    (hf : ∀ m, ρ' (f m) = f.rTensor C (ρ m)) (w : CartierDual R C) (m : M) :
    dualContraction ρ' w (f m) = f (dualContraction ρ w m) := by sorry
