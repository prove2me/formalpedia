-- Prove2me | Theorems.hex_ac.hex_6c.Thm_V7_Stage5AboveTwoLowerS5F_physical_minimizer_iff
-- name    : V7.Stage5AboveTwoLowerS5F.physical_minimizer_iff
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T20:23:05.092411+00:00
-- url     : https://prove2.me/theorems/ac6c14f7-cc29-5492-a620-e6637fae3f85
-- title:
--   Stage5 Above Two Lower S5 F: physical minimizer iff
-- statement:
--   The Stage5 Above Two Lower S5 F construction uses the physical minimizer iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalAnalytic.lean#L119-L138
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage5AboveTwoLowerS5F/PhysicalAnalytic.lean#L119-L138

import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
import Mathlib.Data.Real.Pointwise
import Definitions.hex_a0.hex_63.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalAnalytic
set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open scoped Pointwise

theorem V7.Stage5AboveTwoLowerS5F.physical_minimizer_iff (x0 : Point d) {L R rT : ℝ}
    (hL : 0 < L) (hR : 0 < R) (hrT : 0 < rT)
    (bar : PairOracle d) (x : Point d) :
    x ∈ O3.MinimizerSet (physicalOracle x0 L R rT bar).value ↔
      physicalBackward x0 R rT x ∈ O3.MinimizerSet bar.value := by sorry
