-- Prove2me | Theorems.hex_78.hex_85.Thm_Formalism_L2_G_Pend_root_mem_range
-- name    : Formalism.L2.G.Pend.root_mem_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T17:17:47.012634+00:00
-- url     : https://prove2.me/theorems/78858692-8d0c-5d06-a7a1-66386d65e5c9
-- title:
--   Pend: root mem range
-- statement:
--   The Pend construction uses the root mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L86-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L86-L97

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
variable (p : ℕ) [hp : Fact p.Prime]

theorem Formalism.L2.G.Pend.root_mem_range {ζ : ℂ_[p]} {n : ℕ} (hn : 0 < n) (hc : Nat.Coprime n p) (hζ : ζ ^ n = 1) :
    ζ ∈ Set.range (wToC p) := by sorry
