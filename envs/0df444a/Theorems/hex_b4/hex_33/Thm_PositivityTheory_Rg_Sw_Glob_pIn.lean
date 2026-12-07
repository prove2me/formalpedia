-- Prove2me | Theorems.hex_b4.hex_33.Thm_PositivityTheory_Rg_Sw_Glob_pIn
-- name    : PositivityTheory.Rg.Sw.Glob.pIn
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T15:23:02.468013+00:00
-- url     : https://prove2.me/theorems/b4336d49-e3a8-5c23-ba00-60c806faba6c
-- title:
--   Glob: p In
-- statement:
--   The Glob construction uses the p In property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/PIn.lean#L9-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/PIn.lean#L9-L15

import Definitions.hex_72.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_LocRedField
import Definitions.hex_bc.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_PIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.StdUnn
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob

theorem PositivityTheory.Rg.Sw.Glob.pIn : PIn := by sorry
