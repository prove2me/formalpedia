-- Prove2me | Theorems.hex_79.hex_e7.Thm_Formalism_BasicNotions_FvalP_g
-- name    : Formalism.BasicNotions.FvalP_g
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T03:35:00.048588+00:00
-- url     : https://prove2.me/theorems/79e7c387-2caf-5c73-a498-34c48aedb4f7
-- title:
--   Basic Notions: Fval P g
-- statement:
--   The Basic Notions construction uses the Fval P g property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L199-L199
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/DataForced.lean#L199-L199

import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_e4.hex_cb.Def_Formalism_LocalRingCardinality_DataForced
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
open Formalism.FrobeniusOrbits Formalism.MainNotions.G
open scoped BigOperators
variable {D : D7} (L : SizeData₂ D) (j : ℕ) {p : ℕ}

theorem Formalism.BasicNotions.FvalP_g (hg : p ∈ L.gTypes) : FvalP L j p = FTypeG D j := by sorry
