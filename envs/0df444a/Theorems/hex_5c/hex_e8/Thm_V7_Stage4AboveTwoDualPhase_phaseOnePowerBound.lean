-- Prove2me | Theorems.hex_5c.hex_e8.Thm_V7_Stage4AboveTwoDualPhase_phaseOnePowerBound
-- name    : V7.Stage4AboveTwoDualPhase.phaseOnePowerBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T10:52:46.54049+00:00
-- url     : https://prove2.me/theorems/5ce8f5ef-868d-4650-89c6-864e3dd52744
-- title:
--   Stage4 Above Two Dual Phase: phase One Power Bound
-- statement:
--   The Stage4 Above Two Dual Phase construction uses the phase One Power Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L30-L89
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L30-L89

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
set_option autoImplicit true
open V7 V7.Stage4AboveTwoDualPhase

theorem V7.Stage4AboveTwoDualPhase.phaseOnePowerBound (p : ℝ) (hp : 2 < p) (n : ℕ) (hn : 1 ≤ n)
    (data : AbovePrimalPhaseData p d n)
    (hass : AbovePrimalPhaseAssumptions data) (z : Point d)
    (hzstar : data.oracle.value z = data.fstar)
    (hznorm : lpNorm p z ≤ 1)
    (hu : data.u = plateauU p (1 / p) n)
    (hdw : data.dw = plateauDw p (1 / p) n) :
    data.oracle.value (data.x n) - data.fstar ≤
      aboveHp p / (n : ℝ) ^ ((p + 2) / p) := by sorry
