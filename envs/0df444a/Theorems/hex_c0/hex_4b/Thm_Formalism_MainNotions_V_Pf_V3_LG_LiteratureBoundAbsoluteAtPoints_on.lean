-- Prove2me | Theorems.hex_c0.hex_4b.Thm_Formalism_MainNotions_V_Pf_V3_LG_LiteratureBoundAbsoluteAtPoints_on
-- name    : Formalism.MainNotions.V.Pf.V3.LG.LiteratureBoundAbsoluteAtPoints.on
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T17:08:15.963124+00:00
-- url     : https://prove2.me/theorems/c04b9918-7a6c-5f16-845c-885d0e9e1c7d
-- title:
--   Literature Bound Absolute At Points: on
-- statement:
--   The Literature Bound Absolute At Points construction uses the on property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/StrictlyAntitoneWeights/AntitoneWeightsLemma/LiteratureFamilyBoundOfMembers.lean#L60-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/ValuationFrobeniusEpsilon/LeastPrimeTwists/StrictlyAntitoneWeights/AntitoneWeightsLemma/LiteratureFamilyBoundOfMembers.lean#L60-L61

import Mathlib
import Definitions.hex_63.hex_f7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_UnitaryThreeHeightBounds
import Definitions.hex_a6.hex_a7.Def_Formalism_SharpRestriction_ValuationFrobeniusEpsilon_LeastPrimeTwists_StrictlyAntitoneWeights_AntitoneWeightsLemma_LiteratureFamilyBoundOfMembers
import Theorems.hex_c8.hex_92.Thm_Formalism_MainNotions_UnitaryThreeHeightBounds_UniformFreeExponentAllRecords_on

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TV NumberField IsDedekindDomain
open Formalism Formalism.MainNotions Formalism.MainNotions.V Formalism.MainNotions.V.Pf Formalism.MainNotions.V.Pf.V3 Formalism.MainNotions.V.Pf.V3.LG
open Formalism.MainNotions.UnitaryThreeHeightBounds
variable {D : D7} (V : VData D)
variable {V}
variable (D V)
variable {D V}

theorem Formalism.MainNotions.V.Pf.V3.LG.LiteratureBoundAbsoluteAtPoints.on (h : LiteratureBoundAbsoluteAtPoints) (𝒞 : ∀ D : D7, VData D → Prop) : LiteratureBoundAbsoluteOnClass 𝒞 := by sorry
