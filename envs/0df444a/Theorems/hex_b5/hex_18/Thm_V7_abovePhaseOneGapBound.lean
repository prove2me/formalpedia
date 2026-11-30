-- Prove2me | Theorems.hex_b5.hex_18.Thm_V7_abovePhaseOneGapBound
-- name    : V7.abovePhaseOneGapBound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T12:07:37.222359+00:00
-- url     : https://prove2.me/theorems/b518db74-ca3c-5ecc-a51b-0b2ba73e124d
-- title:
--   V7: above Phase One Gap Bound
-- statement:
--   The V7 construction uses the above Phase One Gap Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L299-L309
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage4AboveTwoDualPhase/PhaseBounds.lean#L299-L309

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
set_option autoImplicit true
open V7

theorem V7.abovePhaseOneGapBound (p : ℝ) (hp : 2 < p) (n : ℕ) (hn : 1 ≤ n)
    (data : AbovePrimalPhaseData p d n)
    (hass : AbovePrimalPhaseAssumptions data) (z : Point d)
    (hzstar : data.oracle.value z = data.fstar)
    (hznorm : lpNorm p z ≤ 1)
    (hu : data.u = Stage4AboveTwoDualPhase.plateauU p (1 / p) n)
    (hdw : data.dw = Stage4AboveTwoDualPhase.plateauDw p (1 / p) n) :
    data.oracle.value (data.x n) - data.fstar ≤
      aboveHp p / (n : ℝ) ^ ((p + 2) / p) := by sorry
