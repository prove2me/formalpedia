-- Prove2me | Theorems.hex_6d.hex_16.Thm_PI_FoldDCUnfold_W_foldDCUnfold_of
-- name    : PI.FoldDCUnfold.W.foldDCUnfold_of
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T05:30:20.93686+00:00
-- url     : https://prove2.me/theorems/6d161e7e-6fdb-4f6f-b693-a7c6438b942f
-- title:
--   W: fold DCUnfold of
-- statement:
--   The W construction uses the fold DCUnfold of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FoldingUnfolding/FoldDCUnfoldOf.lean#L66-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/FoldingUnfolding/FoldDCUnfoldOf.lean#L66-L107

import Mathlib
import Definitions.hex_86.hex_50.Def_Formalism_PeriodIntegrals_FoldDCUnfold
import Definitions.hex_3d.hex_f2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_FoldUnfold
import Definitions.hex_d3.hex_aa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FoldingUnfolding_TransExists
import Definitions.hex_c6.hex_a7.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FoldingUnfolding_FoldDCUnfoldOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal NNReal
open Formalism.L2.SG.FoldBound Formalism.L2.SG.PoincareSeriesSquareIntegrable
open PI PI.FoldDCUnfold PI.FoldDCUnfold.W
universe u

theorem PI.FoldDCUnfold.W.foldDCUnfold_of (h0 : TransExists.{u}) (h1 : TransIndep.{u}) (h2 : TransProd.{u})
    (h3 : DCTrans.{u}) (hU : PI.FoldUnfold.FoldUnfold.{u}) : PI.FoldDCUnfold.FoldDCUnfold.{u} := by sorry
