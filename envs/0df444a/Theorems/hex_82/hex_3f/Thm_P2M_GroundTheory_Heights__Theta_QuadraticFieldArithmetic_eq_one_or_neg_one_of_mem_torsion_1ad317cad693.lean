-- Prove2me | Theorems.hex_82.hex_3f.Thm_P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_eq_one_or_neg_one_of_mem_torsion_1ad317cad693
-- name    : P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_eq_one_or_neg_one_of_mem_torsion_1ad317cad693
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:37:29.171296+00:00
-- url     : https://prove2.me/theorems/823ff4ad-4e7c-5eac-a58c-bb2c941933f3
-- title:
--   P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic eq one or neg one of mem torsion 1ad317cad693: P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic eq one or neg one of mem torsio
-- statement:
--   The P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic eq one or neg one of mem torsion 1ad317cad693 construction uses the P2 M Ground Theory Heights  Theta Quadratic Field Arithmetic eq one or neg one of mem torsion 1ad317cad693 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L305-L363
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/MirabolicInduction/EqOneOrNegOneOfMemTorsion.lean#L305-L363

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

theorem P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_eq_one_or_neg_one_of_mem_torsion_1ad317cad693 (hdp : d.Prime) (hd7 : 4 < d) (hx : x ^ 2 = -(d : K))
    {u : (𝓞 K)ˣ} (hu : u ∈ Units.torsion K) : u = 1 ∨ u = -1 := by sorry

alias «GroundTheory».«Heights₂».«Theta».«QuadraticFieldArithmetic».«eq_one_or_neg_one_of_mem_torsion» := P2M_GroundTheory_Heights__Theta_QuadraticFieldArithmetic_eq_one_or_neg_one_of_mem_torsion_1ad317cad693
