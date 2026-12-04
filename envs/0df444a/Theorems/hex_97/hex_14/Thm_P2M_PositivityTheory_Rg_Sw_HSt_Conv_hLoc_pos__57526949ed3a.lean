-- Prove2me | Theorems.hex_97.hex_14.Thm_P2M_PositivityTheory_Rg_Sw_HSt_Conv_hLoc_pos__57526949ed3a
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_Conv_hLoc_pos__57526949ed3a
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:42:49.591936+00:00
-- url     : https://prove2.me/theorems/9714530c-025a-5d97-817b-bf186765c769
-- title:
--   P2 M Positivity Theory Rg Sw HSt Conv h Loc pos  57526949ed3a: P2 M Positivity Theory Rg Sw HSt Conv h Loc pos  57526949ed3a
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Conv h Loc pos  57526949ed3a construction uses the P2 M Positivity Theory Rg Sw HSt Conv h Loc pos  57526949ed3a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/IntegralRestrictC.lean#L22-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/IntegralRestrictC.lean#L22-L22

import Mathlib
import Definitions.hex_37.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_RcCongr
import Definitions.hex_ad.hex_46.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_Nonzero
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Definitions.hex_bc.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_RightConn
import Definitions.hex_66.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_IntegralRestrictC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Set Filter Topology
open scoped NNReal
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.Conv
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.AbsSt PositivityTheory.Rg.Sw.HSt PositivityTheory.Rg.Sw.HSt.GRH
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_PositivityTheory_Rg_Sw_HSt_Conv_hLoc_pos__57526949ed3a (g : GR n) : 0 < hLoc g := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«Conv».«hLoc_pos'» := P2M_PositivityTheory_Rg_Sw_HSt_Conv_hLoc_pos__57526949ed3a
