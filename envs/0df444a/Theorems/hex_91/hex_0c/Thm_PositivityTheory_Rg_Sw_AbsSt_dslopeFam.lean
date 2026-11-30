-- Prove2me | Theorems.hex_91.hex_0c.Thm_PositivityTheory_Rg_Sw_AbsSt_dslopeFam
-- name    : PositivityTheory.Rg.Sw.AbsSt.dslopeFam
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:15:32.07359+00:00
-- url     : https://prove2.me/theorems/910c392f-1de5-5323-9d55-c1731cbfbbd0
-- title:
--   Abs St: dslope Fam
-- statement:
--   The Abs St construction uses the dslope Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ClmCircleIntegral.lean#L73-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/AbsoluteConvergence/ClmCircleIntegral.lean#L73-L110

import Mathlib
import Definitions.hex_ee.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_BanachHol
import Definitions.hex_1b.hex_0d.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_ClmCircleIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set Filter Topology Metric Complex Real
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt

theorem PositivityTheory.Rg.Sw.AbsSt.dslopeFam : DslopeFam := by sorry
