-- Prove2me | Theorems.hex_a9.hex_58.Thm_Formalism_BasicNotions_Scale_ez_pos
-- name    : Formalism.BasicNotions.Scale.ez_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T17:16:28.329312+00:00
-- url     : https://prove2.me/theorems/a9580fcb-e745-518c-9f39-934d375d8ecf
-- title:
--   Scale: ez pos
-- statement:
--   The Scale construction uses the ez pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParams₂.lean#L24-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataParams₂.lean#L24-L24

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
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
open NumberField IsDedekindDomain
open Formalism.BasicNotions.Scale
variable (s : Scale)

theorem Formalism.BasicNotions.Scale.ez_pos : 0 < s.ez := by sorry
