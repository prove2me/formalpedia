-- Prove2me | Theorems.hex_a2.hex_42.Thm_GlobalTheory_Jet_FormGap_ps_entry
-- name    : GlobalTheory.Jet.FormGap.ps_entry
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T16:42:45.764981+00:00
-- url     : https://prove2.me/theorems/a242feae-ebc1-5654-ace8-ca8f4239afdf
-- title:
--   Form Gap: ps entry
-- statement:
--   The Form Gap construction uses the ps entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyUJ.lean#L117-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/EventuallyUJ.lean#L117-L131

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

theorem GlobalTheory.Jet.FormGap.ps_entry {lam abelian₂ : Fin n → ℝ} {w : S} {τ : Mt → (S →L[ℂ] S)} (hτ : IsTau ε abelian₂ τ w)
    (hτσ : ∀ k ∈ Kset ε, ∀ v : S, (τ k v : H) = σ (k.map star) v) {z : Mt} (hz : z.map star ∈ U1 ε) (x y : H) :
    ⟪S.orthogonalProjectionOnto y, ps ε lam τ w (z.map star) (S.orthogonalProjectionOnto x)⟫_ℂ = (Module.finrank ℂ S : ℂ) *
      ∫ k : KG ε, Phi lam (((toMK k)⁻¹ * z * toMK k).map star) *
        (⟪y, σ (toMK k) (w : H)⟫_ℂ * ⟪σ (toMK k) (w : H), x⟫_ℂ) ∂(muK ε) := by sorry
