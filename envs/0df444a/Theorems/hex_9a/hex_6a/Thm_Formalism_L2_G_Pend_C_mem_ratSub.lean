-- Prove2me | Theorems.hex_9a.hex_6a.Thm_Formalism_L2_G_Pend_C_mem_ratSub
-- name    : Formalism.L2.G.Pend.C_mem_ratSub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T11:46:56.820683+00:00
-- url     : https://prove2.me/theorems/9a6a5b2d-e894-5360-8a29-88f36b4f9038
-- title:
--   Pend: C mem rat Sub
-- statement:
--   The Pend construction uses the C mem rat Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L401-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L401-L403

import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
import Definitions.hex_e0.hex_e0.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_ExistsCoprimePowEqOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem Formalism.L2.G.Pend.C_mem_ratSub {a : ℂ_[p]} (ha : a ∈ Wp p) : algebraMap ℂ_[p] (PowerSeries ℂ_[p]) a ∈ ratSub p := by sorry
