-- Prove2me | Theorems.hex_bc.hex_f6.Thm_Formalism_MainNotions_flipOneThree_Pf_restCloudMaps_of
-- name    : Formalism.MainNotions.flipOneThree.Pf.restCloudMaps_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T21:20:29.952563+00:00
-- url     : https://prove2.me/theorems/bcf64028-da3d-59ad-836b-aab519198913
-- title:
--   Pf: rest Cloud Maps of
-- statement:
--   The Pf construction uses the rest Cloud Maps of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CloudC.lean#L32-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/HermitianTensor/CloudC.lean#L32-L110

import Definitions.hex_19.hex_8a.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CcDualWtAnti
import Definitions.hex_a7.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.LatticeSystems Formalism.GradedWeylDivisibility

theorem Formalism.MainNotions.flipOneThree.Pf.restCloudMaps_of (h : RestCloudLat) (hIncl : DualHeightInclusion) : RestCloudMaps := by sorry
