-- Prove2me | Theorems.hex_9d.hex_b4.Thm_PositivityTheory_RgJS_BetaAllContinuity_continuous_hN
-- name    : PositivityTheory.RgJS.BetaAllContinuity.continuous_hN
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:07.426547+00:00
-- url     : https://prove2.me/theorems/9db496c8-8dc6-5485-93bf-c3ed3e735965
-- title:
--   Beta All Continuity: continuous h N
-- statement:
--   The Beta All Continuity construction uses the continuous h N property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ContinuityOfH/BetaAllOfGenerating.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ContinuityOfH/BetaAllOfGenerating.lean#L13-L15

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
open PositivityTheory.RgJS.BetaAllContinuity
variable {m : ℕ}

theorem PositivityTheory.RgJS.BetaAllContinuity.continuous_hN (p : ℕ) : Continuous fun α : Fin m → ℂ => hN p α := by sorry
