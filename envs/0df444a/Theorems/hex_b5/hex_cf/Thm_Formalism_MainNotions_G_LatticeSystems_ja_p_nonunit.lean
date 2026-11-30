-- Prove2me | Theorems.hex_b5.hex_cf.Thm_Formalism_MainNotions_G_LatticeSystems_ja_p_nonunit
-- name    : Formalism.MainNotions.G.LatticeSystems.ja_p_nonunit
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T06:21:45.559371+00:00
-- url     : https://prove2.me/theorems/b5cf932b-d73d-43b1-9fc4-ad23dbaf83a9
-- title:
--   Lattice Systems: ja p nonunit
-- statement:
--   The Lattice Systems construction uses the ja p nonunit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4252-L4271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L4252-L4271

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

theorem Formalism.MainNotions.G.LatticeSystems.ja_p_nonunit (G : GAtP p) (v : Fin G.P.nV) : ¬ IsUnit (p : G.O) := by sorry
