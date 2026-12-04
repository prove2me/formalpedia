-- Prove2me | Theorems.hex_69.hex_d4.Thm_GlobalTheory_KFinSmoothModel_exists_smooth_ext
-- name    : GlobalTheory.KFinSmoothModel.exists_smooth_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:10:21.510716+00:00
-- url     : https://prove2.me/theorems/69d45df0-f790-5397-999a-6faa8e390761
-- title:
--   KFin Smooth Model: exists smooth ext
-- statement:
--   The KFin Smooth Model construction uses the exists smooth ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/KFiniteVectorsSmoothHypDet.lean#L55-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/KFiniteVectorsSmoothHypDet.lean#L55-L107

import Mathlib
import Definitions.hex_f3.hex_a5.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmooth
import Definitions.hex_6a.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntertwinerOfKFiniteVectors
import Definitions.hex_77.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DifferentiableAtOrbit
import Definitions.hex_3f.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedRepConjMaxCompactIntertwinesStatement
import Definitions.hex_e0.hex_3b.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_Garding
import Definitions.hex_1c.hex_8b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_KFiniteVectorsSmoothHypDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology Set Filter
open scoped ContDiff
open GlobalTheory GlobalTheory.KFinSmoothModel
open PI.UpqRep CompanionTheory.D.gk.admitted CompanionTheory.D.gk.admitted.Gard
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem GlobalTheory.KFinSmoothModel.exists_smooth_ext {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)} (hσ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) σ)
    (hcont : ∀ v, ContinuousOn (fun g => σ g v) (UJset ε)) (Y : Submodule ℂ H) [FiniteDimensional ℂ Y]
    (hY : ∀ T : H →L[ℂ] H, (∀ k ∈ Kset ε, ∀ u, T (σ k u) = σ k (T u)) → ∀ y ∈ Y, T y ∈ Y) {v : H} (hv : v ∈ Y)
    {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] (γ : P → Matrix (Fin n) (Fin n) ℂ)
    (hγ : ∀ a b, ContDiff ℝ ∞ fun t => γ t a b) (hγU : ∀ t, γ t ∈ UJset ε) :
    ContDiff ℝ ∞ fun t => σ (γ t) v := by sorry
