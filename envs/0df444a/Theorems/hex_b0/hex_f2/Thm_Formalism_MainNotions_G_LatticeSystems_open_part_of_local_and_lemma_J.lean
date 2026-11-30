-- Prove2me | Theorems.hex_b0.hex_f2.Thm_Formalism_MainNotions_G_LatticeSystems_open_part_of_local_and_lemma_J
-- name    : Formalism.MainNotions.G.LatticeSystems.open_part_of_local_and_lemma_J
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T09:05:42.209772+00:00
-- url     : https://prove2.me/theorems/b0f21102-2819-5455-a136-18c8091aaf0a
-- title:
--   Lattice Systems: open part of local and lemma J
-- statement:
--   The Lattice Systems construction uses the open part of local and lemma J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2446-L2448
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2446-L2448

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0
variable {p : ℕ}

theorem Formalism.MainNotions.G.LatticeSystems.open_part_of_local_and_lemma_J (G : GAtP p) (hD : ∀ v, RestLocD G v) (hJ : RestJAll G) : RemainingCountingStatement G := by sorry
