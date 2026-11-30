-- Prove2me | Theorems.hex_9e.hex_ff.Thm_PositivityTheory_RgHe3_comp_proof
-- name    : PositivityTheory.RgHe3.comp_proof
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:29:22.678153+00:00
-- url     : https://prove2.me/theorems/9effbf9b-8d87-572b-b7f2-cfd777161d3e
-- title:
--   Rg He3: comp proof
-- statement:
--   The Rg He3 construction uses the comp proof property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirCommutation/CommCasimirCasimirK.lean#L159-L276
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/CasimirCommutation/CommCasimirCasimirK.lean#L159-L276

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Definitions.hex_4d.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_CasimirCommutation_CommCasimirCasimirK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Module.End
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
open CompactOperatorsAlt

theorem PositivityTheory.RgHe3.comp_proof : SqId → Comp := by sorry
