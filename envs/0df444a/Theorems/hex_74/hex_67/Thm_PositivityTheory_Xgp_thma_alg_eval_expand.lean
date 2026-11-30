-- Prove2me | Theorems.hex_74.hex_67.Thm_PositivityTheory_Xgp_thma_alg_eval_expand
-- name    : PositivityTheory.Xgp.thma_alg.eval_expand
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:57:16.225708+00:00
-- url     : https://prove2.me/theorems/74670a6a-f60e-593c-9137-5864d0e75267
-- title:
--   thma alg: eval expand
-- statement:
--   The thma alg construction uses the eval expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XThmaAlg.lean#L41-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XThmaAlg.lean#L41-L51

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

theorem PositivityTheory.Xgp.thma_alg.eval_expand {σ : Type} [Fintype σ] (n : ℕ) (a : (Fin n → σ) → ℝ)
    (ha : ∀ (π : Equiv.Perm (Fin n)) w, a (w ∘ π) = a w) (c e : σ → ℝ) (t : ℝ) :
    MvPolynomial.eval (fun x => c x + t * e x) (formPoly n a) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * t ^ j * polar n a (mix j e c) := by sorry
