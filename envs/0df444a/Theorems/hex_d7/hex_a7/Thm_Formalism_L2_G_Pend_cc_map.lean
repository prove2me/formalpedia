-- Prove2me | Theorems.hex_d7.hex_a7.Thm_Formalism_L2_G_Pend_cc_map
-- name    : Formalism.L2.G.Pend.cc_map
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T11:46:53.579901+00:00
-- url     : https://prove2.me/theorems/d7a77962-a844-5e14-8d40-a92bccae96e4
-- title:
--   Pend: cc map
-- statement:
--   The Pend construction uses the cc map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L411-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L411-L413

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

theorem Formalism.L2.G.Pend.cc_map (b : PowerSeries (K0 p)) :
    PowerSeries.constantCoeff (PowerSeries.map (k0ToC p) b) = k0ToC p (PowerSeries.constantCoeff b) := by sorry
