-- Prove2me | Theorems.hex_c4.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_eval_momentPoly_a46e65f7667b
-- name    : P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_eval_momentPoly_a46e65f7667b
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:29:11.712929+00:00
-- url     : https://prove2.me/theorems/c44ee79f-41cb-5ecd-862e-eb01807f9b4f
-- title:
--   P2 M Ground Theory Heights  Heights Inter Fibre Local eval moment Poly a46e65f7667b: P2 M Ground Theory Heights  Heights Inter Fibre Local eval moment Poly a46e65f7667b
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Fibre Local eval moment Poly a46e65f7667b construction uses the P2 M Ground Theory Heights  Heights Inter Fibre Local eval moment Poly a46e65f7667b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L98-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreLocal.lean#L98-L111

import Mathlib
import Definitions.hex_f9.hex_64.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaA
import Definitions.hex_eb.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaB
import Definitions.hex_c5.hex_b3.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Assembly
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.AI
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.FibreLocal

theorem P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_eval_momentPoly_a46e65f7667b {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℝ)
    (Q : MvPolynomial (Fin 3) (Ω → ℝ)) (hQ : ∀ m, Integrable (fun p => w p * coeff m Q p) μ)
    (a : Fin 3 → ℝ) :
    eval a (momentPoly μ w Q) = ∫ p, w p * eval₂ (Pi.evalRingHom (fun _ : Ω => ℝ) p) a Q ∂μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«FibreLocal».«eval_momentPoly» := P2M_GroundTheory_Heights__Heights_Inter_FibreLocal_eval_momentPoly_a46e65f7667b
