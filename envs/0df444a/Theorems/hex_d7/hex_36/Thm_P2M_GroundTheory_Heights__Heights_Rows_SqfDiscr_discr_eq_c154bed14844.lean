-- Prove2me | Theorems.hex_d7.hex_36.Thm_P2M_GroundTheory_Heights__Heights_Rows_SqfDiscr_discr_eq_c154bed14844
-- name    : P2M_GroundTheory_Heights__Heights_Rows_SqfDiscr_discr_eq_c154bed14844
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:59:06.812193+00:00
-- url     : https://prove2.me/theorems/d736d73f-2293-505b-938e-50aaec663f5c
-- title:
--   P2 M Ground Theory Heights  Heights Rows Sqf Discr discr eq c154bed14844: P2 M Ground Theory Heights  Heights Rows Sqf Discr discr eq c154bed14844
-- statement:
--   The P2 M Ground Theory Heights  Heights Rows Sqf Discr discr eq c154bed14844 construction uses the P2 M Ground Theory Heights  Heights Rows Sqf Discr discr eq c154bed14844 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/QuadraticFields/PSqfDiscr.lean#L114-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/QuadraticFields/PSqfDiscr.lean#L114-L138

import Mathlib
import Definitions.hex_01.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_SqfDiscr
import Definitions.hex_b4.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_EqOneOrNegOneOfMemTorsion
import Definitions.hex_61.hex_89.Def_GroundTheory_HeightsAndTheta_Heights_QuadraticFields_PSqfDiscr
import Theorems.hex_1e.hex_51.Thm_P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_discr_eq_34f7353273f2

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

theorem P2M_GroundTheory_Heights__Heights_Rows_SqfDiscr_discr_eq_c154bed14844 (hsq : Squarefree d) (hd4 : d % 4 = 3) (hx : x ^ 2 = -(d : K)) :
    discr K = -(d : ℤ) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Rows».«SqfDiscr».«discr_eq» := P2M_GroundTheory_Heights__Heights_Rows_SqfDiscr_discr_eq_c154bed14844
