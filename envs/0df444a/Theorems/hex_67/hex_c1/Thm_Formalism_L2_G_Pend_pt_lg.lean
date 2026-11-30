-- Prove2me | Theorems.hex_67.hex_c1.Thm_Formalism_L2_G_Pend_pt_lg
-- name    : Formalism.L2.G.Pend.pt_lg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T19:08:49.38001+00:00
-- url     : https://prove2.me/theorems/67c1ac46-1e9b-5b26-87dd-d9e667bddd39
-- title:
--   Pend: pt lg
-- statement:
--   The Pend construction uses the pt lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CoeffOneLNe.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/PendingLemmas/CoeffOneLNe.lean#L53-L58

import Definitions.hex_f9.hex_87.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSq
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_91.hex_aa.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_CoeffOneLNe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Pend
open MvPowerSeries Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta Formalism.MainNotions.J
variable {p : ℕ} [Fact p.Prime] (g : G1 p)

theorem Formalism.L2.G.Pend.pt_lg (hex : PowerSeries.constantCoeff g.ex = 0) (hinv : PowerSeries.subst g.ex g.l = PowerSeries.X)
    {σ : Type} {a : MvPowerSeries σ ℂ_[p]} (ha : constantCoeff a = 0) : g.pt (g.lg a) = a := by sorry
