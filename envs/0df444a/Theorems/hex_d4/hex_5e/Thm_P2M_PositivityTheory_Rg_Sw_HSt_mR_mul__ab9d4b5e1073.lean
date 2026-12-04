-- Prove2me | Theorems.hex_d4.hex_5e.Thm_P2M_PositivityTheory_Rg_Sw_HSt_mR_mul__ab9d4b5e1073
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_mR_mul__ab9d4b5e1073
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:50:10.514151+00:00
-- url     : https://prove2.me/theorems/d45efcda-be8c-50bf-8500-2b51e7017f31
-- title:
--   P2 M Positivity Theory Rg Sw HSt m R mul  ab9d4b5e1073: P2 M Positivity Theory Rg Sw HSt m R mul  ab9d4b5e1073
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt m R mul  ab9d4b5e1073 construction uses the P2 M Positivity Theory Rg Sw HSt m R mul  ab9d4b5e1073 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/TopHolPf.lean#L31-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/TopHolPf.lean#L31-L31

import Definitions.hex_37.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_RcCongr
import Definitions.hex_84.hex_11.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_MapsToUpToSign
import Definitions.hex_10.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_FactorL
import Definitions.hex_29.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_HolParam
import Definitions.hex_82.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AbsoluteConvergence_LocOpA
import Definitions.hex_5c.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_TopHolPf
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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.HSt
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.SiegelWeilFormula PositivityTheory.Rg.Sw.AbsSt
variable {n : ℕ}
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

theorem P2M_PositivityTheory_Rg_Sw_HSt_mR_mul__ab9d4b5e1073 (g h : GR n) : mR (g * h) = mR g * mR h := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«mR_mul'» := P2M_PositivityTheory_Rg_Sw_HSt_mR_mul__ab9d4b5e1073
