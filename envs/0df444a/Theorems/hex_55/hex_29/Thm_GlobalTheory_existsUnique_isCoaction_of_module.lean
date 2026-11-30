-- Prove2me | Theorems.hex_55.hex_29.Thm_GlobalTheory_existsUnique_isCoaction_of_module
-- name    : GlobalTheory.existsUnique_isCoaction_of_module
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:45:05.216948+00:00
-- url     : https://prove2.me/theorems/5529e544-4bd5-4f90-9517-fb86d262f052
-- title:
--   Global Theory: exists Unique is Coaction of module
-- statement:
--   The Global Theory construction uses the exists Unique is Coaction of module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L154-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L154-L164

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
variable [Coalgebra R C]

theorem GlobalTheory.existsUnique_isCoaction_of_module [Module.Finite R C] [Module.Projective R C]
    [Module (CartierDual R C) M] [IsScalarTower R (CartierDual R C) M] :
    ∃! ρ : M →ₗ[R] M ⊗[R] C, IsCoaction ρ ∧
      ∀ (w : CartierDual R C) (m : M), dualContraction ρ w m = w • m := by sorry
