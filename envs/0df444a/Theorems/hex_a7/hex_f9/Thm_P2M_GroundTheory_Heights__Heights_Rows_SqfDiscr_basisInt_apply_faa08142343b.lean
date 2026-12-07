-- Prove2me | Theorems.hex_a7.hex_f9.Thm_P2M_GroundTheory_Heights__Heights_Rows_SqfDiscr_basisInt_apply_faa08142343b
-- name    : P2M_GroundTheory_Heights__Heights_Rows_SqfDiscr_basisInt_apply_faa08142343b
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:32:36.981484+00:00
-- url     : https://prove2.me/theorems/a7f983c1-d227-5bea-9fb2-770846987a70
-- title:
--   P2 M Ground Theory Heights  Heights Rows Sqf Discr basis Int apply faa08142343b: P2 M Ground Theory Heights  Heights Rows Sqf Discr basis Int apply faa08142343b
-- statement:
--   The P2 M Ground Theory Heights  Heights Rows Sqf Discr basis Int apply faa08142343b construction uses the P2 M Ground Theory Heights  Heights Rows Sqf Discr basis Int apply faa08142343b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/QuadraticFields/PSqfDiscr.lean#L110-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/QuadraticFields/PSqfDiscr.lean#L110-L112

import Mathlib
import Definitions.hex_01.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_SqfDiscr
import Definitions.hex_b4.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_EqOneOrNegOneOfMemTorsion
import Definitions.hex_61.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_PSqfDiscr
import Theorems.hex_76.hex_93.Thm_P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_basisInt_apply_29c43bdc1253

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Rows
open GroundTheory.Heights₂.Heights.Rows.SqfDiscr
open NumberField Module Polynomial GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] {d : ℕ} {x : K}

theorem P2M_GroundTheory_Heights__Heights_Rows_SqfDiscr_basisInt_apply_faa08142343b (hsq : Squarefree d) (hd4 : d % 4 = 3) (hx : x ^ 2 = -(d : K)) :
    ⇑(basisInt hsq hd4 hx) = ![1, omega hd4 hx] := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Rows».«SqfDiscr».«basisInt_apply» := P2M_GroundTheory_Heights__Heights_Rows_SqfDiscr_basisInt_apply_faa08142343b
