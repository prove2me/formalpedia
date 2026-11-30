-- Prove2me | Theorems.hex_7c.hex_62.Thm_Formalism_MainNotions_G_LatticeSystems_ch_step
-- name    : Formalism.MainNotions.G.LatticeSystems.ch_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:56:45.77167+00:00
-- url     : https://prove2.me/theorems/7c6228b7-8d49-4059-8620-5d74dc9ee952
-- title:
--   Lattice Systems: ch step
-- statement:
--   The Lattice Systems construction uses the ch step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L791-L803
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LatticeSystems.lean#L791-L803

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

theorem Formalism.MainNotions.G.LatticeSystems.ch_step (G : GAtP p) (t : Fin G.P.nV → ℕ) (σ : Fin G.P.nV → Slot) (v : Fin G.P.nV)
    (s1 s2 : Slot) (c : G.O)
    (hloc : ∀ Lv, IsLattice (G.P.W v) Lv → ∀ z ∈ piLattice₂ G v (t v) s1 Lv, c • z ∈ piLattice₂ G v (t v) s2 Lv)
    (x : G.Fn) (hx : x ∈ latSys G t (Function.update σ v s1)) :
    c • x ∈ latSys G t (Function.update σ v s2) := by sorry
