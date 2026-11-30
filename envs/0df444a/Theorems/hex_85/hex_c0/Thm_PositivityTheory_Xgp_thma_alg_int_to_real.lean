-- Prove2me | Theorems.hex_85.hex_c0.Thm_PositivityTheory_Xgp_thma_alg_int_to_real
-- name    : PositivityTheory.Xgp.thma_alg.int_to_real
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:10:52.449131+00:00
-- url     : https://prove2.me/theorems/85c09bf6-1af0-5d97-b6da-6f2401fd8130
-- title:
--   thma alg: int to real
-- statement:
--   The thma alg construction uses the int to real property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XThmaAlg.lean#L93-L119
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XThmaAlg.lean#L93-L119

import Mathlib
import Definitions.hex_d9.hex_70.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_Pull1
import Definitions.hex_35.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_TsgPolyVolPolyCoeffEven
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_39.hex_04.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_AgreementIffGuarded
import Definitions.hex_41.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_SymExp
import Definitions.hex_1f.hex_96.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XThmaAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.thma_alg

theorem PositivityTheory.Xgp.thma_alg.int_to_real {σ : Type} [Fintype σ] (n m : ℕ) (a : (Fin n → σ) → ℝ) (b : (Fin m → σ) → ℝ) (k l : ℕ)
    (e : σ → ℝ) (a₀ : σ) (t : ℝ)
    (h : ∀ z : σ → ℤ, z a₀ = 0 → polar n a (mix k e fun x => (z x : ℝ)) = t * polar m b (mix l e fun x => (z x : ℝ)))
    (c : σ → ℝ) (hc : c a₀ = 0) : polar n a (mix k e c) = t * polar m b (mix l e c) := by sorry
