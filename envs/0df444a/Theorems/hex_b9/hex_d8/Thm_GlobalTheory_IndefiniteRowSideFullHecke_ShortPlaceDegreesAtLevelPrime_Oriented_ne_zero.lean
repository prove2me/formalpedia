-- Prove2me | Theorems.hex_b9.hex_d8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ShortPlaceDegreesAtLevelPrime_Oriented_ne_zero
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ShortPlaceDegreesAtLevelPrime.Oriented.ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T05:52:55.53261+00:00
-- url     : https://prove2.me/theorems/b9d8e535-9633-584f-9dd8-075a1e788871
-- title:
--   Oriented: ne zero
-- statement:
--   The Oriented construction uses the ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GoodPlaces/ShortAtLevelPrime.lean#L49-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GoodPlaces/ShortAtLevelPrime.lean#L49-L53

import Mathlib
import Definitions.hex_76.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_FullExists
import Definitions.hex_1b.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_RecPJThAllNeBot
import Definitions.hex_32.hex_d7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_PlaceIntegralUnramified
import Definitions.hex_66.hex_c5.Def_Development_AbelianVarietyTheory_BlockTheory_GoodPlaces_ShortAtLevelPrime
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ShortPlaceDegreesAtLevelPrime
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
variable {D : D7}

theorem GlobalTheory.IndefiniteRowSideFullHecke.ShortPlaceDegreesAtLevelPrime.Oriented.ne_zero {T : Full D} {i : Fin 2} {π : 𝓞 D.host.E} (h : Oriented T i π) :
    π ≠ 0 ∧ T.Q.H.bar π ≠ 0 := by sorry
