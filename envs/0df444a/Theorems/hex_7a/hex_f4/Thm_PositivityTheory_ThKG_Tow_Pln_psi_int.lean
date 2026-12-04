-- Prove2me | Theorems.hex_7a.hex_f4.Thm_PositivityTheory_ThKG_Tow_Pln_psi_int
-- name    : PositivityTheory.ThKG.Tow.Pln.psi_int
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T21:50:11.020008+00:00
-- url     : https://prove2.me/theorems/7af485a2-5c60-525d-8586-8560b3a9db33
-- title:
--   Pln: psi int
-- statement:
--   The Pln construction uses the psi int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneCodiff.lean#L45-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/TowerModels/PlaneCodiff.lean#L45-L51

import Definitions.hex_b5.hex_05.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneForm
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_22.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_TrSumOf
import Definitions.hex_58.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SumEmbeddingsEqRealAddComplex
import Definitions.hex_43.hex_78.Def_Development_WeilBound_ThetaLifts_TowerModels_PlaneCodiff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Tow PositivityTheory.ThKG.Tow.Pln
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem PositivityTheory.ThKG.Tow.Pln.psi_int {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (t : F)
    (ht : ∀ a : 𝓞 F, ∃ k : ℤ, Algebra.trace ℚ F ((a : F) * t) = k) (α : Af F) (hα : ∀ v, α v ∈ v.adicCompletionIntegers F) :
    ψ (pairA F 0 (α * algebraMap F (Af F) t)) = 1 := by sorry
