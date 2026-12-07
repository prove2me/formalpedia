-- Prove2me | Theorems.hex_58.hex_2e.Thm_P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_LFunction_kronecker_eq_1c6f4086daab
-- name    : P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_LFunction_kronecker_eq_1c6f4086daab
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:38:23.460835+00:00
-- url     : https://prove2.me/theorems/582ede96-3bef-5b08-a15c-3222b7f8e8d6
-- title:
--   P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic LFunction kronecker eq 1c6f4086daab: P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic LFunction kronecker eq 1c6f4086daab
-- statement:
--   The P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic LFunction kronecker eq 1c6f4086daab construction uses the P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic LFunction kronecker eq 1c6f4086daab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L426-L442
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L426-L442

import Mathlib
import Definitions.hex_90.hex_b4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_QuadraticConductor
import Definitions.hex_04.hex_ba.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_CfunOmStatements
import Definitions.hex_b4.hex_6c.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_EqOneOrNegOneOfMemTorsion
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.QuadraticFieldArithmetic
open NumberField Module Polynomial
variable {K : Type} [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K] {d : ℕ} {x : K}

theorem P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_LFunction_kronecker_eq_1c6f4086daab [hdf : Fact d.Prime] (hd4 : d % 4 = 3) (hx : x ^ 2 = -(d : K))
    (s : ℂ) :
    DirichletCharacter.LFunction (GroundTheory.Global.Quadratic.kronecker K) s =
      DirichletCharacter.LFunction (legendreCharacter d) s := by sorry

alias «GroundTheory».«Heights₂».«Theta».«QuadraticFieldArithmetic».«LFunction_kronecker_eq» := P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_LFunction_kronecker_eq_1c6f4086daab
