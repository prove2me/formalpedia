-- Prove2me | Theorems.hex_69.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_coeff_momentPoly_33f0fd0114bf
-- name    : P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_coeff_momentPoly_33f0fd0114bf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:07:21.727987+00:00
-- url     : https://prove2.me/theorems/699c0e6e-444c-5e6b-a28a-120688780806
-- title:
--   P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment coeff moment Poly 33f0fd0114bf: P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment coeff moment Poly 33f0fd0114bf
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment coeff moment Poly 33f0fd0114bf construction uses the P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment coeff moment Poly 33f0fd0114bf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreMoment.lean#L15-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreMoment.lean#L15-L24

import Mathlib
import Definitions.hex_48.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreLocal
import Definitions.hex_9d.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StDiagFibreMoment
import Definitions.hex_cf.hex_ab.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StDiagFibreFubini
import Definitions.hex_0a.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PDiagFibreMoment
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
open MeasureTheory MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section
open GroundTheory.Heights₂.Heights.Inter.DiagFibreMoment

theorem P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_coeff_momentPoly_33f0fd0114bf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℝ)
    (Q : MvPolynomial (Fin 3) (Ω → ℝ)) (m : Fin 3 →₀ ℕ) :
    coeff m (momentPoly μ w Q) = ∫ p, w p * coeff m Q p ∂μ := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«DiagFibreMoment».«coeff_momentPoly» := P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_coeff_momentPoly_33f0fd0114bf
