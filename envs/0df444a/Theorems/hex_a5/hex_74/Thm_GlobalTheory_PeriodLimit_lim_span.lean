-- Prove2me | Theorems.hex_a5.hex_74.Thm_GlobalTheory_PeriodLimit_lim_span
-- name    : GlobalTheory.PeriodLimit.lim_span
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T13:03:45.30782+00:00
-- url     : https://prove2.me/theorems/a5745714-81c5-556c-8414-44ebc2701b91
-- title:
--   Period Limit: lim span
-- statement:
--   The Period Limit construction uses the lim span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBound.lean#L111-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolydiscUniformHermitianBound.lean#L111-L141

import Mathlib
import Definitions.hex_8a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCochFrame
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_c5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodChartUniformConstantsHalfPolydisc
import Definitions.hex_e0.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulInvMulPosSemidefUniformBound
import Definitions.hex_c5.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SchurComplementBlockQuadraticLowerBound
import Definitions.hex_4f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolydiscUniformHermitianBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
open GlobalTheory GlobalTheory.PeriodLimit

theorem GlobalTheory.PeriodLimit.lim_span {Z : Type} (F : Filter Z) {g g' : ℕ} (G : Z → Matrix (Fin g) (Fin g) ℂ) (K : ℝ)
    (hK : ∀ᶠ z in F, ∀ u w, ‖hermForm (G z) u w‖ ≤ K * ‖u‖ * ‖w‖)
    (π : (Fin g → ℂ) →ₗ[ℂ] (Fin g' → ℂ)) (H' : Matrix (Fin g') (Fin g') ℂ) (Λ : Set (Fin g → ℂ))
    (h : ∀ v ∈ Λ, ∀ w ∈ Λ, ∃ ζ ζ' : Z → Fin g → ℂ, Tendsto ζ F (𝓝 v) ∧ Tendsto ζ' F (𝓝 w) ∧
      ∀ᶠ z in F, (hermForm (G z) (ζ z) (ζ' z)).im = (hermForm H' (π v) (π w)).im) :
    ∀ v ∈ Submodule.span ℝ Λ, ∀ w ∈ Submodule.span ℝ Λ,
      Tendsto (fun z => (hermForm (G z) v w).im) F (𝓝 (hermForm H' (π v) (π w)).im) := by sorry
