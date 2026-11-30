-- Prove2me | Theorems.hex_a2.hex_e8.Thm_PositivityTheory_RgJS_BetaAllContinuity_continuous_hZ
-- name    : PositivityTheory.RgJS.BetaAllContinuity.continuous_hZ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-30T15:34:04.767007+00:00
-- url     : https://prove2.me/theorems/a2e895a2-0f14-517d-94b4-b264c4740ecf
-- title:
--   Beta All Continuity: continuous h Z
-- statement:
--   The Beta All Continuity construction uses the continuous h Z property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ContinuityOfH/BetaAllOfGenerating.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ContinuityOfH/BetaAllOfGenerating.lean#L17-L22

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

theorem PositivityTheory.RgJS.BetaAllContinuity.continuous_hZ (z : ℤ) : Continuous fun α : Fin m → ℂ => hZ z α := by sorry
