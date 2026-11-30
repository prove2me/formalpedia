-- Prove2me | Theorems.hex_a4.hex_0f.Thm_Formalism_L2_G_Pend_inv_mem_ratSub
-- name    : Formalism.L2.G.Pend.inv_mem_ratSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:26:03.042126+00:00
-- url     : https://prove2.me/theorems/a40fbed2-b7c4-4883-8247-6ee765ec5143
-- title:
--   Pend: inv mem rat Sub
-- statement:
--   The Pend construction uses the inv mem rat Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L415-L425
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L415-L425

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
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}

theorem Formalism.L2.G.Pend.inv_mem_ratSub {f : PowerSeries ℂ_[p]} (hf : f ∈ ratSub p) : f⁻¹ ∈ ratSub p := by sorry
