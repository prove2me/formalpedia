-- Prove2me | Theorems.hex_96.hex_f6.Thm_Formalism_MainNotions_G_LatticeSystems_open_part_of_lemma_J
-- name    : Formalism.MainNotions.G.LatticeSystems.open_part_of_lemma_J
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:48:11.299719+00:00
-- url     : https://prove2.me/theorems/96f65d1e-2ad7-5f9a-b48d-512880106dcf
-- title:
--   Lattice Systems: open part of lemma J
-- statement:
--   The Lattice Systems construction uses the open part of lemma J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2468-L2468
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L2468-L2468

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

theorem Formalism.MainNotions.G.LatticeSystems.open_part_of_lemma_J (G : GAtP p) (hJ : RestJAll G) : RemainingCountingStatement G := by sorry
