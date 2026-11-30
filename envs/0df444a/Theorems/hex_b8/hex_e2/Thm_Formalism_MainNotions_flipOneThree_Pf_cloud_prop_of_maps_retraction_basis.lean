-- Prove2me | Theorems.hex_b8.hex_e2.Thm_Formalism_MainNotions_flipOneThree_Pf_cloud_prop_of_maps_retraction_basis
-- name    : Formalism.MainNotions.flipOneThree.Pf.cloud_prop_of_maps_retraction_basis
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:58:29.137584+00:00
-- url     : https://prove2.me/theorems/b8e240f4-5f93-57da-9832-f3ee2e7026b6
-- title:
--   Pf: cloud prop of maps retraction basis
-- statement:
--   The Pf construction uses the cloud prop of maps retraction basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudPropOfMapsRetractionBasis.lean#L36-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/CloudPropOfMapsRetractionBasis.lean#L36-L54

import Definitions.hex_9b.hex_ed.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudCount
import Definitions.hex_93.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_LemmaSMat
import Definitions.hex_e9.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_CloudPropOfMapsRetractionBasis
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames

theorem Formalism.MainNotions.flipOneThree.Pf.cloud_prop_of_maps_retraction_basis (hC : RestCloudMaps) (hRet : LatRetract) (hBP : BePerfect) (hD3 : DualHeightBasis) : CloudLowerBoundWeyl := by sorry
