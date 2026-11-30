-- Prove2me | Theorems.hex_7e.hex_f2.Thm_Formalism_L2_G_Pend_range_wToC
-- name    : Formalism.L2.G.Pend.range_wToC
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:08:45.408359+00:00
-- url     : https://prove2.me/theorems/7ef26187-95bd-5949-8355-bb79ded747a7
-- title:
--   Pend: range w To C
-- statement:
--   The Pend construction uses the range w To C property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L123-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L123-L129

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

theorem Formalism.L2.G.Pend.range_wToC : Set.range (wToC p) = (Formalism.MainNotions.GL3Theta.Wp p : Set ℂ_[p]) := by sorry
