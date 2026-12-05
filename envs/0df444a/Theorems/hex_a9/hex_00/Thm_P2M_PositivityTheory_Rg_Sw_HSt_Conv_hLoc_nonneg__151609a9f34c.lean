-- Prove2me | Theorems.hex_a9.hex_00.Thm_P2M_PositivityTheory_Rg_Sw_HSt_Conv_hLoc_nonneg__151609a9f34c
-- name    : P2M_PositivityTheory_Rg_Sw_HSt_Conv_hLoc_nonneg__151609a9f34c
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T11:49:56.532183+00:00
-- url     : https://prove2.me/theorems/a9005546-16cf-576d-9c92-0169a026cbb2
-- title:
--   P2 M Positivity Theory Rg Sw HSt Conv h Loc nonneg  151609a9f34c: P2 M Positivity Theory Rg Sw HSt Conv h Loc nonneg  151609a9f34c
-- statement:
--   The P2 M Positivity Theory Rg Sw HSt Conv h Loc nonneg  151609a9f34c construction uses the P2 M Positivity Theory Rg Sw HSt Conv h Loc nonneg  151609a9f34c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/IntegralRestrictC.lean#L20-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/IntegralRestrictC.lean#L20-L20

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

theorem P2M_PositivityTheory_Rg_Sw_HSt_Conv_hLoc_nonneg__151609a9f34c (g : GR n) : 0 ≤ hLoc g := by sorry

alias «PositivityTheory».«Rg».«Sw».«HSt».«Conv».«hLoc_nonneg'» := P2M_PositivityTheory_Rg_Sw_HSt_Conv_hLoc_nonneg__151609a9f34c
