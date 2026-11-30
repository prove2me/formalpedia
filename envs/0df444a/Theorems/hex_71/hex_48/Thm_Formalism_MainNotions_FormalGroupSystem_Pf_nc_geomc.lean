-- Prove2me | Theorems.hex_71.hex_48.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_nc_geomc
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.nc_geomc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:08:37.576857+00:00
-- url     : https://prove2.me/theorems/7148375f-f998-508b-8c7a-2a05c755f998
-- title:
--   Pf: nc geomc
-- statement:
--   The Pf construction uses the nc geomc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcSummableMin.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/NcSummableMin.lean#L29-L32

import Definitions.hex_09.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_RelativePresentationOfD7
import Definitions.hex_d3.hex_d7.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_NcSummableMin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Finset

theorem Formalism.MainNotions.FormalGroupSystem.Pf.nc_geomc (p : ℕ) (hp : 2 ≤ p) (c : ℝ) :
    HasSum (fun e : ℕ => c / ((p : ℝ)) ^ (2 * e + 1)) (c * Formalism.MainNotions.FormalGroupSystem.gam p) := by sorry
