-- Prove2me | Theorems.hex_5b.hex_e0.Thm_PositivityTheory_Xgp_c_grad_atlas_local_bd
-- name    : PositivityTheory.Xgp.c_grad_atlas.local_bd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:52:17.174811+00:00
-- url     : https://prove2.me/theorems/5be08b3a-e1a4-5277-bfef-0f2adc0c1567
-- title:
--   c grad atlas: local bd
-- statement:
--   The c grad atlas construction uses the local bd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCGradAtlas.lean#L58-L166
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XCGradAtlas.lean#L58-L166

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_99.hex_f2.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsPeriodOn
import Definitions.hex_d8.hex_8f.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XCGradAtlas
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_grad_atlas

theorem PositivityTheory.Xgp.c_grad_atlas.local_bd {e : ℕ} {X : Type} [TopologicalSpace X] (A B : FinHolAtlas e X) (L : LocPot X)
    (s : X → X → ℂ) (hs : IsSection A L s) (hn : ∀ y, logNormSec L s y ≤ 0) (hAB : A.Compatible B)
    (ph : X → ℝ) (hph : A.SmoothOn (bdry s)ᶜ ph) (j : Fin B.n) (y₀ : Fin e → ℂ) (hy₀ : y₀ ∈ (B.chart j).target)
    (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (V : Set X) (c : ℝ) (hψ : IsCompatChart A ψ) (hV : IsOpen V)
    (hx : (B.chart j).symm y₀ ∈ V) (hVs : V ⊆ ψ.source)
    (hb : ∀ x' ∈ V, x' ∉ bdry s →
      ‖fderiv ℝ (ph ∘ ψ.symm) (ψ x')‖ ≤ c * rW L s x' ^ c * Real.exp (rW L s x' / 2)) :
    ∃ C₅, ∀ᶠ y in 𝓝 y₀, ∀ C, C₅ ≤ C → (B.chart j).symm y ∉ bdry s →
      ‖fderiv ℝ (ph ∘ (B.chart j).symm) y‖ ≤
        C * rW L s ((B.chart j).symm y) ^ C * Real.exp (rW L s ((B.chart j).symm y) / 2) := by sorry
