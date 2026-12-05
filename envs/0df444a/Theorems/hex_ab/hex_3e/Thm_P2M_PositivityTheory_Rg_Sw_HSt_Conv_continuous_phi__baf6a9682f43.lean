-- Prove2me | Theorems.hex_ab.hex_3e.Thm_P2M_PositivityTheory_Rg_Sw_HSt_Conv_continuous_phi__baf6a9682f43
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_Conv_continuous_phi__baf6a9682f43
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:54.180379+00:00
-- url     : https://prove2.me/theorems/ab3e3aa4-fed9-5d00-836e-230f8b443f67
-- title:
--   P2 M Positivity Theory Rg Sw HSt Conv continuous phi  baf6a9682f43: P2 M Positivity Theory Rg Sw HSt Conv continuous phi  baf6a9682f43
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Conv continuous phi  baf6a9682f43 construction uses the P2 M Positivity Theory Rg Sw HSt Conv continuous phi  baf6a9682f43 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/IntegralRestrictC.lean#L32-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/IntegralRestrictC.lean#L32-L37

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

theorem P2M_PositivityTheory_Rg_Sw_HSt_Conv_continuous_phi__baf6a9682f43 (m : ℕ) (e : ℤ) :
    Continuous fun p : GR n × ℂ => phi m e p.2 p.1 := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«Conv».«continuous_phi₂» := P2M_PositivityTheory_Rg_Sw_HSt_Conv_continuous_phi__baf6a9682f43
