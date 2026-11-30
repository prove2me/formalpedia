-- Prove2me | Theorems.hex_4a.hex_42.Thm_LevelTowerAlt_orb_limit
-- name    : LevelTowerAlt.orb_limit
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:50:24.33813+00:00
-- url     : https://prove2.me/theorems/4a425b7a-2ce7-53fb-8374-1aba403bbf8b
-- title:
--   Level Tower Alt: orb limit
-- statement:
--   The Level Tower Alt construction uses the orb limit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/NonemptyComponentModel.lean#L33-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/NonemptyComponentModel.lean#L33-L61

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_cf.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_BoundedStatements
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ExistsAnalyticLogResolutionStatement
import Definitions.hex_1d.hex_86.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MultiprojectivePointsNonemptyStatement
import Definitions.hex_b4.hex_e9.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NonemptyComponentModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
open ReciprocityTheory.AnForm (levi)
open LevelTowerAlt
variable {K : Type} {J : K → Type}

theorem LevelTowerAlt.orb_limit {α : Type} {F : Filter α} [F.NeBot] {a b : α → (Σ k, J k) → ℂ} {a₀ b₀ : (Σ k, J k) → ℂ}
    (ha : ∀ p, Tendsto (fun w => a w p) F (𝓝 (a₀ p))) (hb : ∀ p, Tendsto (fun w => b w p) F (𝓝 (b₀ p)))
    (h : ∀ᶠ w in F, ReciprocityTheory.ChartRestriction.G.Geo.SameOrbit (a w) (b w)) (h₀ : ∀ k, ∃ i, a₀ ⟨k, i⟩ ≠ 0)
    (h₁ : ∀ k, ∃ i, b₀ ⟨k, i⟩ ≠ 0) : ReciprocityTheory.ChartRestriction.G.Geo.SameOrbit a₀ b₀ := by sorry
