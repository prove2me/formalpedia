-- Prove2me | Theorems.hex_b0.hex_9b.Thm_Formalism_MainNotions_J_subtraction_formal_group_log
-- name    : Formalism.MainNotions.J.subtraction_formal_group_log
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:11:43.889478+00:00
-- url     : https://prove2.me/theorems/b09b2dcb-a575-530f-95b4-6281761f8368
-- title:
--   J: subtraction formal group log
-- statement:
--   The J construction uses the subtraction formal group log property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSu.lean#L109-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSu.lean#L109-L142

import Definitions.hex_4a.hex_25.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSt
import Definitions.hex_01.hex_ac.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open MvPowerSeries Formalism.MainNotions.G Formalism.BasicNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.GL3Theta NumberField
variable {p : ℕ} [Fact p.Prime] (g : G1 p) {σ τ : Type}
variable (i0 : K0 p →+* ℂ_[p]) (be : MvPowerSeries (Fin 2) (K0 p)) (ep : ℂ_[p])

theorem Formalism.MainNotions.J.subtraction_formal_group_log (hex : PowerSeries.constantCoeff g.ex = 0)
    (be_tie : subst ![C ep * g.lg (X (0 : Fin 2)), C ep * g.lg (X (1 : Fin 2))] (map i0 be) =
      g.be (X (0 : Fin 2)) (X (1 : Fin 2)))
    {x y : MvPowerSeries τ (K0 p)} {a b : MvPowerSeries τ ℂ_[p]}
    (hx : LogOf g i0 ep x a) (hy : LogOf g i0 ep y b) :
    subst (diagS (PowerSeries.C ep * g.l)) (map i0 (sub2 p be x y)) = g.be a b := by sorry
