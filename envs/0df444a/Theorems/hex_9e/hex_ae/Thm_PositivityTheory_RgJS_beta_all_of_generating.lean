-- Prove2me | Theorems.hex_9e.hex_ae.Thm_PositivityTheory_RgJS_beta_all_of_generating
-- name    : PositivityTheory.RgJS.beta_all_of_generating
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-30T15:34:05.977247+00:00
-- url     : https://prove2.me/theorems/9eae5e12-c615-5be4-878d-3ed522feda39
-- title:
--   Rg JS: beta all of generating
-- statement:
--   The Rg JS construction uses the beta all of generating property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ContinuityOfH/BetaAllOfGenerating.lean#L32-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ContinuityOfH/BetaAllOfGenerating.lean#L32-L131

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_f9.hex_e7.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ContinuityOfH_BetaAllOfGenerating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Filter Topology GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open PositivityTheory PositivityTheory.RgJS
open BetaAllContinuity

theorem PositivityTheory.RgJS.beta_all_of_generating : BetaGen → SumBd → SchurJT → BetaAll := by sorry
