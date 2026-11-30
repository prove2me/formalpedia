-- Prove2me | Theorems.hex_c6.hex_0c.Thm_AnalyticReference_An_exists_val_fam
-- name    : AnalyticReference.An.exists_val_fam
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:13:22.213441+00:00
-- url     : https://prove2.me/theorems/c60c8ada-931e-508d-9380-32e58cb6deea
-- title:
--   An: exists val fam
-- statement:
--   The An construction uses the exists val fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/AnalyticAtEval.lean#L183-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CentralCharts/AnalyticAtEval.lean#L183-L211

import Mathlib
import Definitions.hex_b7.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSegreChartFrames
import Definitions.hex_21.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ValAtIffValueAtStatement
import Definitions.hex_80.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ConstantsInCoordRatioFieldStatement
import Definitions.hex_9f.hex_a2.Def_Development_WeilBound_CoreStatements_CentralCharts_AnalyticAtEval
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AnalyticReference AnalyticReference.An
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open Filter Topology
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}

theorem AnalyticReference.An.exists_val_fam (hT : CoordTie ℤ ξ (segreCoord y)) (hall : ∀ q : X, genPt ξ ⤳ q) {n : ℕ}
    {gm : (Fin n → ℂ) → (Σ k, J k) → ℂ} (hq : ∀ q, AnalyticAt ℂ (fun t => gm t q) 0)
    {z₀ : Spec (CommRingCat.of ℂ) ⟶ X} (hz : CoordsAt ξ y z₀ (gm 0)) {a : Ω} {v₀ : ℂ} (hv : ValAt ξ z₀ a v₀) :
    ∃ F : (Fin n → ℂ) → ℂ, AnalyticAt ℂ F 0 ∧ F 0 = v₀ ∧
      ∀ᶠ t in 𝓝 (0 : Fin n → ℂ), ∀ z : Spec (CommRingCat.of ℂ) ⟶ X, CoordsAt ξ y z (gm t) → ValAt ξ z a (F t) := by sorry
