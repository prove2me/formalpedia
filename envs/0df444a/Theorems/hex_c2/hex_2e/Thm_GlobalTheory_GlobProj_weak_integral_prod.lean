-- Prove2me | Theorems.hex_c2.hex_2e.Thm_GlobalTheory_GlobProj_weak_integral_prod
-- name    : GlobalTheory.GlobProj.weak_integral_prod
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:49:52.675324+00:00
-- url     : https://prove2.me/theorems/c22eef70-fb70-57b5-9398-3472bec9f4e6
-- title:
--   Glob Proj: weak integral prod
-- statement:
--   The Glob Proj construction uses the weak integral prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalConvolutionOrthogonalProjectorProof.lean#L19-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/GlobalConvolutionOrthogonalProjectorProof.lean#L19-L50

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_64.hex_e1.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_ModularCharacterEqOneOnExpHermitian
import Definitions.hex_49.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RightRegularRepUnitaryStronglyContinuous
import Definitions.hex_6a.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletedTensorDiscreteSeriesIrreducibleFormalDeStatement
import Definitions.hex_02.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIrrAndDenseOfIsFdegG
import Definitions.hex_17.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProjAbsHolds
import Definitions.hex_45.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralInvOfSupport
import Definitions.hex_ea.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalConvolutionOrthogonalProjectorProof
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.GlobProj

theorem GlobalTheory.GlobProj.weak_integral_prod {X Y H : Type} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (R : X × Y → (H →L[ℂ] H)) (A : X → (H →L[ℂ] H)) (B : Y → (H →L[ℂ] H))
    (hR : ∀ g k, R (g, k) = A g * B k) (hn : ∀ z v, ‖R z v‖ = ‖v‖)
    (a : X → ℂ) (e : Y → ℂ) (ha : Integrable a μ) (he : Integrable e ν) (P E : H →L[ℂ] H)
    (hP : ∀ x y : H, ⟪x, P y⟫_ℂ = ∫ g, a g * ⟪x, A g y⟫_ℂ ∂μ)
    (hE : ∀ x y : H, ⟪x, E y⟫_ℂ = ∫ k, e k * ⟪x, B k y⟫_ℂ ∂ν) (x y : H)
    (hm : AEStronglyMeasurable (fun z => ⟪x, R z y⟫_ℂ) (μ.prod ν)) :
    ⟪x, (P.comp E) y⟫_ℂ = ∫ z, (a z.1 * e z.2) * ⟪x, R z y⟫_ℂ ∂(μ.prod ν) := by sorry
