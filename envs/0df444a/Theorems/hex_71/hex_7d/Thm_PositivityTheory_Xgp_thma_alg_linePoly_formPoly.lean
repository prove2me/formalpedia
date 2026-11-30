-- Prove2me | Theorems.hex_71.hex_7d.Thm_PositivityTheory_Xgp_thma_alg_linePoly_formPoly
-- name    : PositivityTheory.Xgp.thma_alg.linePoly_formPoly
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:10:52.991765+00:00
-- url     : https://prove2.me/theorems/717dc4cb-d1e8-59ca-bf4f-4865545e3e27
-- title:
--   thma alg: line Poly form Poly
-- statement:
--   The thma alg construction uses the line Poly form Poly property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XThmaAlg.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XThmaAlg.lean#L65-L75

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

theorem PositivityTheory.Xgp.thma_alg.linePoly_formPoly {σ : Type} [Fintype σ] (D : ℕ) (b : (Fin D → σ) → ℝ)
    (hb : ∀ (π : Equiv.Perm (Fin D)) w, b (w ∘ π) = b w) (c : σ → ℝ) (e : σ → ℤ) :
    linePoly c e (formPoly D b) =
      volPoly D fun j => (1 / 2) ^ j * polar D b (mix j (fun x => (e x : ℝ)) c) := by sorry
