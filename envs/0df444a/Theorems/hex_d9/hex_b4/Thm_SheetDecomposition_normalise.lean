-- Prove2me | Theorems.hex_d9.hex_b4.Thm_SheetDecomposition_normalise
-- name    : SheetDecomposition.normalise
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:23:22.634121+00:00
-- url     : https://prove2.me/theorems/d9b4e43b-6386-528f-892c-8a3f0ae2d71c
-- title:
--   Sheet Decomposition: normalise
-- statement:
--   The Sheet Decomposition construction uses the normalise property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolRed.lean#L97-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/BallVolRed.lean#L97-L111

import Definitions.hex_6d.hex_a2.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolDefs
import Definitions.hex_a8.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ConjugateUniversalFamily
import Definitions.hex_37.hex_80.Def_Development_WeilBound_CoreStatements_VolumeEquality_BallVolRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SheetDecomposition
open NumberField Matrix MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.DictMeas
  GlobalTheory.CompanionTheory.Ar.Cusp.ConjFam
open scoped ComplexOrder
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Ψ : Type} [Fintype Ψ] {j j' n g : ℕ} {Λ : Type}
  [AddCommGroup Λ] [Module (𝓞 E) Λ]

theorem SheetDecomposition.normalise (F : UnivFam E Ψ j j' n g Λ) (r : 𝓞 E) (d : ℕ) (hr : r ^ 2 = -(d : 𝓞 E))
    (hc : ∀ τ τ', F.σ τ r = F.σ τ' r) {Γ : Subgroup (Λ ≃ₗ[𝓞 E] Λ)} {FF : Set (Fin n → ℂ)} (h : F.IsFundSet Γ FF) :
    ∃ (F₁ : UnivFam E Ψ j j' n g Λ) (FF₁ : Set (Fin n → ℂ)), (∀ τ, F₁.σ τ r = Complex.I * ((Real.sqrt d : ℝ) : ℂ)) ∧
      (F₁.form = F.form ∨ F₁.form = -F.form) ∧ F₁.IsFundSet Γ FF₁ ∧ ballMeas F₁.q FF₁ = ballMeas F.q FF := by sorry
