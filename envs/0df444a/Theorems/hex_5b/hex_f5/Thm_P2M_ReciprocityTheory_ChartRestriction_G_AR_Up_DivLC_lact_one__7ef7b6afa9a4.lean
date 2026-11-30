-- Prove2me | Theorems.hex_5b.hex_f5.Thm_P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_lact_one__7ef7b6afa9a4
-- name    : P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_lact_one__7ef7b6afa9a4
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-25T05:16:04.34518+00:00
-- url     : https://prove2.me/theorems/5bf57feb-e601-4c27-9adf-c4a4c4e01384
-- title:
--   P2 M Reciprocity Theory Chart Restriction G AR Up Div LC lact one  7ef7b6afa9a4: P2 M Reciprocity Theory Chart Restriction G AR Up Div LC lact one  7ef7b6afa9a4
-- statement:
--   The P2 M Reciprocity Theory Chart Restriction G AR Up Div LC lact one  7ef7b6afa9a4 construction uses the P2 M Reciprocity Theory Chart Restriction G AR Up Div LC lact one  7ef7b6afa9a4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/DivStatementPfLC.lean#L40-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/ArithmeticGeometry/ArakelovVolumes/UpperBounds/DivStatementPfLC.lean#L40-L44

import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_e2.hex_3a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfB
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_08.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLB
import Definitions.hex_8c.hex_6e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_DivStatementPfLC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.DivLC
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates MeasureTheory Topology Filter
  Asymptotics ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)

theorem P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_lact_one__7ef7b6afa9a4 (y : Frame X.Ψ r) : lact (1 : GL (Fin r) E) y = y := by sorry

alias «ReciprocityTheory».«ChartRestriction».«G».«AR».«Up».«DivLC».«lact_one'» := P2M_ReciprocityTheory_ChartRestriction_G_AR_Up_DivLC_lact_one__7ef7b6afa9a4
