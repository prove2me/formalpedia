-- Prove2me | Theorems.hex_aa.hex_25.Thm_Formalism_MainNotions_G_LatticeSystems_pr_iter
-- name    : Formalism.MainNotions.G.LatticeSystems.pr_iter
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:48:14.596302+00:00
-- url     : https://prove2.me/theorems/aa25bb1f-4989-593c-9951-9c8ced43b717
-- title:
--   Lattice Systems: pr iter
-- statement:
--   The Lattice Systems construction uses the pr iter property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L69-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L69-L73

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
variable (G : GAtP p) (y : Fin G.P.nV → Module.End G.O G.Fn) (hy : ∀ v F, y v F = G.yv v F)
include hy

theorem Formalism.MainNotions.G.LatticeSystems.pr_iter (v : Fin G.P.nV) (m : ℕ) (x : G.Fn) : (y v ^ m) x = (G.yv v)^[m] x := by sorry
