-- Prove2me | Theorems.hex_4a.hex_9b.Thm_Formalism_MainNotions_DIV_Inh_orbit_admissible_of_scale
-- name    : Formalism.MainNotions.DIV.Inh.orbit_admissible_of_scale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:50:46.055242+00:00
-- url     : https://prove2.me/theorems/4a9bf3df-493d-5e62-b605-d8e06f7f844d
-- title:
--   Inh: orbit admissible of scale
-- statement:
--   The Inh construction uses the orbit admissible of scale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/LocalNonemptiness/OrbitAdmissibleOfSplitBound.lean#L81-L83

import Definitions.hex_27.hex_e9.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitPlaces
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_4a.hex_18.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_OrbitAdmissibleOfSplitBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces

theorem Formalism.MainNotions.DIV.Inh.orbit_admissible_of_scale (D : D7) (L : SizeData₂ D) (hx : 3 ≤ L.sc.x ^ (L.sc.ez / 5)) : OrbitParityCond D := by sorry
