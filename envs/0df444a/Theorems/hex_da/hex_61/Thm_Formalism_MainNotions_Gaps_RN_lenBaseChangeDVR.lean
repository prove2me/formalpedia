-- Prove2me | Theorems.hex_da.hex_61.Thm_Formalism_MainNotions_Gaps_RN_lenBaseChangeDVR
-- name    : Formalism.MainNotions.Gaps.RN.lenBaseChangeDVR
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:33:15.841515+00:00
-- url     : https://prove2.me/theorems/da61a7df-6a35-5931-a787-efe082ec22dc
-- title:
--   RN: len Base Change DVR
-- statement:
--   The RN construction uses the len Base Change DVR property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RecNZFullLen.lean#L163-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RecNZFullLen.lean#L163-L180

import Definitions.hex_60.hex_8e.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RecNZFullFacts
import Definitions.hex_67.hex_71.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RecNZFullLen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.RN
open TensorProduct IsLocalRing IsDiscreteValuationRing

theorem Formalism.MainNotions.Gaps.RN.lenBaseChangeDVR : LenBaseChangeDVR := by sorry
