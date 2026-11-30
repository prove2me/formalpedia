-- Prove2me | Theorems.hex_a6.hex_d0.Thm_Formalism_MainNotions_G_LatticeSystems_ch_locChain
-- name    : Formalism.MainNotions.G.LatticeSystems.ch_locChain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:22:36.836157+00:00
-- url     : https://prove2.me/theorems/a6d0e4f4-0032-4e8b-b7a8-2100bd1ae1c0
-- title:
--   Lattice Systems: ch loc Chain
-- statement:
--   The Lattice Systems construction uses the ch loc Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L856-L895
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L856-L895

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

theorem Formalism.MainNotions.G.LatticeSystems.ch_locChain (G : GAtP p) (v : Fin G.P.nV) (tv : ℕ) (h : LocalLatticeChain G v tv) :
    RestLocChain G v tv := by sorry
