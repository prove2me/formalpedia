-- Prove2me | Theorems.hex_ac.hex_95.Thm_Formalism_L2_G_lt_cRec
-- name    : Formalism.L2.G.lt_cRec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:55:19.297448+00:00
-- url     : https://prove2.me/theorems/ac95e145-ebae-568f-be97-3955b1f8af82
-- title:
--   G: lt c Rec
-- statement:
--   The G construction uses the lt c Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/WLeWjOne.lean#L85-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/CloudFilling/WLeWjOne.lean#L85-L89

import Definitions.hex_b6.hex_38.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_CloudBound
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_06.Def_Formalism_SharpRestriction_InertJacobiLevels_VVEqEmptyOfNotIsResidueClassZero
import Definitions.hex_82.hex_ac.Def_Formalism_LocalToGlobal_GroupLattices_CloudFilling_WLeWjOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField Formalism.MainNotions.G Formalism.FrobeniusOrbits
open Formalism Formalism.L2 Formalism.L2.G

theorem Formalism.L2.G.lt_cRec {D : D7} (L : SizeData₂ D) : 4 * L.Sc - 1 < (cRec L : ℝ) := by sorry
