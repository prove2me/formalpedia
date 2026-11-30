-- Prove2me | Theorems.hex_6f.hex_69.Thm_Formalism_L2_G_Pend_mem_range_of_closure
-- name    : Formalism.L2.G.Pend.mem_range_of_closure
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:08:42.003402+00:00
-- url     : https://prove2.me/theorems/6f69eff7-f9e1-5ec9-875f-6992e9791bc0
-- title:
--   Pend: mem range of closure
-- statement:
--   The Pend construction uses the mem range of closure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L38-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L38-L58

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

theorem Formalism.L2.G.Pend.mem_range_of_closure {y : ℂ_[p]} (hy : y ∈ closure (Set.range (wToC p))) : y ∈ Set.range (wToC p) := by sorry
