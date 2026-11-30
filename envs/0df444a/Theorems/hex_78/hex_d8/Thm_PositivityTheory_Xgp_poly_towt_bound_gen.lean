-- Prove2me | Theorems.hex_78.hex_d8.Thm_PositivityTheory_Xgp_poly_towt_bound_gen
-- name    : PositivityTheory.Xgp.poly_towt_bound.gen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T23:57:53.368925+00:00
-- url     : https://prove2.me/theorems/78d86d1b-fea2-579d-a263-e9d06c7ab1ff
-- title:
--   poly towt bound: gen
-- statement:
--   The poly towt bound construction uses the gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XPolyTowtBound.lean#L15-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PluriharmonicCharts/XPolyTowtBound.lean#L15-L50

import Mathlib
import Definitions.hex_67.hex_1a.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_PairRelationOfScaledRatio
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_1a.hex_01.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPolyTowtBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.poly_towt_bound

theorem PositivityTheory.Xgp.poly_towt_bound.gen {σ : Type} [Fintype σ] (f : σ → MvPolynomial σ ℝ) (hf : ∀ i, (f i).IsHomogeneous 1) (n : ℕ) :
    ∃ Cst : ℝ, 0 ≤ Cst ∧ ∀ (Q : MvPolynomial σ ℝ) (M : ℝ), Q.IsHomogeneous n →
      (aeval f Q).IsHomogeneous n ∧ ((∀ m, |coeff m Q| ≤ M) → ∀ m, |coeff m (aeval f Q)| ≤ Cst * M) := by sorry
