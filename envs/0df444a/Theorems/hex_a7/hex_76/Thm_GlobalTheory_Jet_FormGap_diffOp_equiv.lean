-- Prove2me | Theorems.hex_a7.hex_76.Thm_GlobalTheory_Jet_FormGap_diffOp_equiv
-- name    : GlobalTheory.Jet.FormGap.diffOp_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T16:42:46.231927+00:00
-- url     : https://prove2.me/theorems/a776e025-a9ef-5c43-bde2-44c673c49a79
-- title:
--   Form Gap: diff Op equiv
-- statement:
--   The Form Gap construction uses the diff Op equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyUJ.lean#L149-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyUJ.lean#L149-L162

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_50.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiPositiveDefiniteCholeskyFormula
import Definitions.hex_7e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_KTypeExtendsHolomorphicComplexifiedK
import Definitions.hex_09.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiPolarDecompositionEquivariance
import Definitions.hex_1a.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiRestrictionHolomorphicNearOne
import Definitions.hex_64.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesRealAnalytic
import Definitions.hex_b4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiEntriesCentreEigenfunctionsDiscreteSeries
import Definitions.hex_35.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivedModuleCoefficientsAndStableFlows
import Definitions.hex_2d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsDerLowKSub
import Definitions.hex_52.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IteratedDerivLine
import Definitions.hex_63.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotCdomAdd
import Definitions.hex_e6.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightDerivativeSumZeroStatement
import Definitions.hex_48.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightGapBoundStatement
import Definitions.hex_5b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HighestWeightEventuallyZeroStatement
import Definitions.hex_02.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LowestKTypeAnalyticStatement
import Definitions.hex_e1.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EventuallyUJ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Jet GlobalTheory.Jet.FormGap
open GlobalTheory.Dec.FormF GlobalTheory.Dec.PsiEig Filter Topology
variable {n : ℕ} {ε : Fin n → Bool}
local notation "Mt" => Matrix (Fin n) (Fin n) ℂ
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
  {S : Submodule ℂ H} [S.HasOrthogonalProjection]

theorem GlobalTheory.Jet.FormGap.diffOp_equiv {lam : Fin n → ℝ} (hlam : IsHCParam lam) (hσ : IsURepOn (UJset ε) σ) (hS : IsKStableOn ε σ S)
    {w : S} {τ : Mt → (S →L[ℂ] S)} (hτ : IsTau ε (lowK ε lam) τ w)
    (hτσ : ∀ k ∈ Kset ε, ∀ v : S, (τ k v : H) = σ (k.map star) v) {g k₁ k₂ : Mt} (hg : g ∈ UJset ε)
    (h₁ : k₁ ∈ Kset ε) (h₂ : k₂ ∈ Kset ε) (x : H) :
    diffOp ε lam σ τ w (k₁ * g * k₂) x = σ k₁ (diffOp ε lam σ τ w g (σ k₂ x)) := by sorry
