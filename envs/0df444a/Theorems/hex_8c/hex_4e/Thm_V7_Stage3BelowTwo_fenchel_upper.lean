-- Prove2me | Theorems.hex_8c.hex_4e.Thm_V7_Stage3BelowTwo_fenchel_upper
-- name    : V7.Stage3BelowTwo.fenchel_upper
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:01:27.843798+00:00
-- url     : https://prove2.me/theorems/8c4e320e-8b46-5b22-b157-d10885a74ce4
-- title:
--   Stage3 Below Two: fenchel upper
-- statement:
--   The Stage3 Below Two construction uses the fenchel upper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwo/Geometry.lean#L115-L133
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwo/Geometry.lean#L115-L133

import Definitions.hex_42.hex_c2.Def_V7_Proofs_Shared
import Definitions.hex_e6.hex_1e.Def_O3_Stage2BelowGeometry
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.Normed.Operator.Asymptotics
import Definitions.hex_32.hex_c5.Def_V7_Proofs_Stage3BelowTwo_Geometry
set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage3BelowTwo

theorem V7.Stage3BelowTwo.fenchel_upper {p : ℝ} (hp : 1 < p) (s x : Point d) :
    pairing s x - belowH p x ≤ belowHstar p s := by sorry
