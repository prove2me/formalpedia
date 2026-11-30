-- Prove2me | Theorems.hex_a3.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_exists_mul_mem_e1d271382a9a
-- name    : P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_exists_mul_mem_e1d271382a9a
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:35:30.847149+00:00
-- url     : https://prove2.me/theorems/a32fa10d-eab1-56dc-a028-f8549ab82ccf
-- title:
--   P2 M Ground Theory Heights  Heights Section Index Norm Alt exists mul mem e1d271382a9a: P2 M Ground Theory Heights  Heights Section Index Norm Alt exists mul mem e1d271382a9a
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Index Norm Alt exists mul mem e1d271382a9a construction uses the P2 M Ground Theory Heights  Heights Section Index Norm Alt exists mul mem e1d271382a9a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionIndexNorm.lean#L59-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionIndexNorm.lean#L59-L85

import Mathlib
import Definitions.hex_a6.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsPointVertRSteps
import Definitions.hex_20.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsInvertibleIdealIndex
import Definitions.hex_ae.hex_79.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLineIndex
import Definitions.hex_a5.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinesLineDegree
import Definitions.hex_6f.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FieldChange
import Definitions.hex_65.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBounded
import Definitions.hex_e2.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionIndexNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.SectionIndexNormAlt
variable {T : Type} {K' : Type} [Field K'] {y : (Σ _ : Unit, T) → K'}

theorem P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_exists_mul_mem_e1d271382a9a {m : Ideal (curveRing y)} (hm : m.IsPrime) {t : T}
    (ht : ∀ u, ∃ a b : curveRing y, b ∉ m ∧ (b : K') * (y ⟨(), u⟩ / y ⟨(), t⟩) = a) {z : K'}
    (hz : z ∈ chartRingZ y (fun _ => t)) : ∃ b : curveRing y, b ∉ m ∧ (b : K') * z ∈ curveRing y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionIndexNormAlt».«exists_mul_mem» := P2M_GroundTheory_Heights__Heights_SectionIndexNormAlt_exists_mul_mem_e1d271382a9a
