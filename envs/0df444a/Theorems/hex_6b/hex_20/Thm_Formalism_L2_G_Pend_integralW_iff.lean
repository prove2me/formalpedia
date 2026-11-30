-- Prove2me | Theorems.hex_6b.hex_20.Thm_Formalism_L2_G_Pend_integralW_iff
-- name    : Formalism.L2.G.Pend.integralW_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:47:04.788188+00:00
-- url     : https://prove2.me/theorems/6b20e964-9a48-576f-888a-2e679e4e0169
-- title:
--   Pend: integral W iff
-- statement:
--   The Pend construction uses the integral W iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L171-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/ExistsCoprimePowEqOne.lean#L171-L179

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
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p}

theorem Formalism.L2.G.Pend.integralW_iff {σ : Type*} (F : MvPowerSeries σ ℂ_[p]) :
    IntegralW F ↔ ∃ b : MvPowerSeries σ (WW p), map (wToC p) b = F := by sorry
