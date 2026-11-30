-- Prove2me | Theorems.hex_4e.hex_c2.Thm_Formalism_MainNotions_G_LatticeSystems_kp_ssIdx_nonempty
-- name    : Formalism.MainNotions.G.LatticeSystems.kp_ssIdx_nonempty
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:47:31.209374+00:00
-- url     : https://prove2.me/theorems/4ec23e1c-71c0-52ad-b79b-ea907bb9f4b4
-- title:
--   Lattice Systems: kp ss Idx nonempty
-- statement:
--   The Lattice Systems construction uses the kp ss Idx nonempty property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L393-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L393-L411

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
open Formalism.MainNotions.G

theorem Formalism.MainNotions.G.LatticeSystems.kp_ssIdx_nonempty (k : ℕ) (ν : Fin k → ℕ) (hν : Antitone ν) : (Formalism.GradedWeylDivisibility.ssIdx k k ν).Nonempty := by sorry
