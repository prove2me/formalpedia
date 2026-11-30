-- Prove2me | Theorems.hex_d5.hex_05.Thm_PI_BeDiagZp_OpsW_psubst_comm
-- name    : PI.BeDiagZp.OpsW.psubst_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T05:24:53.636281+00:00
-- url     : https://prove2.me/theorems/d505361c-8204-5bac-95c0-98920a12982e
-- title:
--   Ops W: psubst comm
-- statement:
--   The Ops W construction uses the psubst comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DiagonalPadicSubstitution/SubstOpsHolds.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/DiagonalPadicSubstitution/SubstOpsHolds.lean#L11-L17

import Definitions.hex_61.hex_ca.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_SubstOps
import Definitions.hex_7c.hex_01.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DiagonalPadicSubstitution_SubstOpsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open PI PI.BeDiagZp PI.BeDiagZp.OpsW
variable {p : ℕ} [Fact p.Prime]

theorem PI.BeDiagZp.OpsW.psubst_comm {σ τ : Type} {s : σ → MvPowerSeries τ ℂ_[p]} (hs : MvPowerSeries.HasSubst s)
    (a : MvPowerSeries σ ℂ_[p]) (ha : MvPowerSeries.constantCoeff a = 0) (f : PowerSeries ℂ_[p]) :
    MvPowerSeries.subst s (PowerSeries.subst a f) = PowerSeries.subst (MvPowerSeries.subst s a) f := by sorry
