-- Prove2me | Theorems.hex_61.hex_17.Thm_GlobalTheory_T_punctPolydiscUniversalCover_open_convex_exp_analytic
-- name    : GlobalTheory.T.punctPolydiscUniversalCover_open_convex_exp_analytic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:11:35.175483+00:00
-- url     : https://prove2.me/theorems/6117e772-3ee0-57b2-a84b-ce9ab782e79d
-- title:
--   T: punct Polydisc Universal Cover open convex exp analytic
-- statement:
--   The T construction uses the punct Polydisc Universal Cover open convex exp analytic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PunctPolydiscUniversalCoverOpenConvexExpAnalyticStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PunctPolydiscUniversalCoverOpenConvexExpAnalyticStatement.lean#L10-L11

import Mathlib
import Definitions.hex_61.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscUniversalCoverOpenConvexExpAnalytic
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_db.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscUniversalCoverOpenConvexExpAnalyticStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.punctPolydiscUniversalCover_open_convex_exp_analytic : ∀ (n a : ℕ), IsOpen (GlobalTheory.ShFam.Hor.logDom n a) ∧ Convex ℝ (GlobalTheory.ShFam.Hor.logDom n a) ∧ (∀ s, AnalyticAt ℂ (GlobalTheory.ShFam.Hor.logExp a : (Fin n → ℂ) → Fin n → ℂ) s) ∧ Set.MapsTo (GlobalTheory.ShFam.Hor.logExp a) (GlobalTheory.ShFam.Hor.logDom n a) (Metric.ball (0 : Fin n → ℂ) 1) := by sorry
