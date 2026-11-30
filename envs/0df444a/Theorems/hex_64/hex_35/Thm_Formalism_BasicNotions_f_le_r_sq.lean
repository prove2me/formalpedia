-- Prove2me | Theorems.hex_64.hex_35.Thm_Formalism_BasicNotions_f_le_r_sq
-- name    : Formalism.BasicNotions.f_le_r_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:01:13.544013+00:00
-- url     : https://prove2.me/theorems/6435a0a6-c682-5e80-807b-84b95182bd58
-- title:
--   Basic Notions: f le r sq
-- statement:
--   The Basic Notions construction uses the f le r sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParams.lean#L322-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParams.lean#L322-L328

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions
open NumberField
open LevelStarExponents

theorem Formalism.BasicNotions.f_le_r_sq (R : Ranks) : R.f ≤ R.r ^ 2 := by sorry
