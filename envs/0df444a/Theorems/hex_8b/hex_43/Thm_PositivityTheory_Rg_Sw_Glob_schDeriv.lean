-- Prove2me | Theorems.hex_8b.hex_43.Thm_PositivityTheory_Rg_Sw_Glob_schDeriv
-- name    : PositivityTheory.Rg.Sw.Glob.schDeriv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:44:41.067134+00:00
-- url     : https://prove2.me/theorems/8b4366c9-f4ae-5faf-b989-a45edf754904
-- title:
--   Glob: sch Deriv
-- statement:
--   The Glob construction uses the sch Deriv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SchDeriv.lean#L13-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/GlobalGaussLaws/SchDeriv.lean#L13-L86

import Definitions.hex_bf.hex_a5.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_NormIterFstComp
import Definitions.hex_f7.hex_ce.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_DerivationOfQuadraticForm
import Definitions.hex_1f.hex_ac.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_GlobalGaussLaws_SchDeriv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology Set
open scoped ContDiff
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.Glob
open SchDH

theorem PositivityTheory.Rg.Sw.Glob.schDeriv : SchDeriv := by sorry
