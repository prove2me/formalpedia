-- Prove2me | Theorems.hex_8f.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_momentPoly_sum_f06cacec067e
-- name    : P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_momentPoly_sum_f06cacec067e
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:40:30.999236+00:00
-- url     : https://prove2.me/theorems/8fbb0a19-c01c-5f0d-b3bb-56b101c74aef
-- title:
--   P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment moment Poly sum f06cacec067e: P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment moment Poly sum f06cacec067e
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment moment Poly sum f06cacec067e construction uses the P2 M Ground Theory Heights  Heights Inter Diag Fibre Moment moment Poly sum f06cacec067e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreMoment.lean#L26-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PDiagFibreMoment.lean#L26-L32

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

theorem P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_momentPoly_sum_f06cacec067e {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (w : Ω → ℝ) (s : Finset ι)
    (Q : ι → MvPolynomial (Fin 3) (Ω → ℝ)) (hQ : ∀ i ∈ s, ∀ m, Integrable (fun p => w p * coeff m (Q i) p) μ) :
    momentPoly μ w (∑ i ∈ s, Q i) = ∑ i ∈ s, momentPoly μ w (Q i) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«DiagFibreMoment».«momentPoly_sum» := P2M_GroundTheory_Heights__Heights_Inter_DiagFibreMoment_momentPoly_sum_f06cacec067e
