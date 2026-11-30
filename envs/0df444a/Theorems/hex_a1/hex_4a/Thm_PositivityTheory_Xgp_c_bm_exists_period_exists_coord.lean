-- Prove2me | Theorems.hex_a1.hex_4a.Thm_PositivityTheory_Xgp_c_bm_exists_period_exists_coord
-- name    : PositivityTheory.Xgp.c_bm_exists_period.exists_coord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T15:34:04.867131+00:00
-- url     : https://prove2.me/theorems/a14aac22-e934-50be-94c3-eabb1c48f135
-- title:
--   c bm exists period: exists coord
-- statement:
--   The c bm exists period construction uses the exists coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodOfFrames.lean#L49-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/ExistsPeriodOfFrames.lean#L49-L96

import Mathlib
import Definitions.hex_5f.hex_55.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_OmHeightslockG
import Definitions.hex_7c.hex_69.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodMatrix
import Definitions.hex_5b.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsContraction
import Definitions.hex_d7.hex_a3.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_ExistsPeriodOfFrames
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField Matrix ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.BMx ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P
open ReciprocityTheory.ChartRestriction.G.Semi
open scoped ComplexOrder
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.c_bm_exists_period
open GlobalTheory.PeriodChart
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {g : ℕ}

theorem PositivityTheory.Xgp.c_bm_exists_period.exists_coord {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {ty : Fin g → (E →+* ℂ)} {t : E →+* ℂ}
    {r : ℕ} (hr : Nat.card {i // ty i = t} = r) {B : Set X} (hB : IsOpen B) {u₀ : X} (hu₀ : u₀ ∈ B)
    {W : X → Matrix (Fin g) (Fin r) ℂ} (hW : HolM B W) (hs : ∀ u ∈ B, ∀ i a, ty i ≠ t → W u i a = 0)
    (hi : ∀ c, W u₀ *ᵥ c = 0 → c = 0) :
    ∃ (B₁ : Set X) (L : X → Matrix (Fin r) (Fin g) ℂ), IsOpen B₁ ∧ u₀ ∈ B₁ ∧ B₁ ⊆ B ∧ HolM B₁ L ∧
      ∀ u ∈ B₁, L u * W u = 1 ∧ W u * L u = Pr ty t := by sorry
