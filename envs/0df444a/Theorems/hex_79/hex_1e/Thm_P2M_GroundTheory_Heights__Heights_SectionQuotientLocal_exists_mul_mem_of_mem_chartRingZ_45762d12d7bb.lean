-- Prove2me | Theorems.hex_79.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_SectionQuotientLocal_exists_mul_mem_of_mem_chartRingZ_45762d12d7bb
-- name    : P2M_GroundTheory_Heights__Heights_SectionQuotientLocal_exists_mul_mem_of_mem_chartRingZ_45762d12d7bb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:35:30.118423+00:00
-- url     : https://prove2.me/theorems/791e5f6f-e1da-5b33-8692-23b339deb9b0
-- title:
--   P2 M Ground Theory Heights  Heights Section Quotient Local exists mul mem of mem chart Ring Z 45762d12d7bb: P2 M Ground Theory Heights  Heights Section Quotient Local exists mul mem of mem chart Ring
-- statement:
--   The P2 M Ground Theory Heights  Heights Section Quotient Local exists mul mem of mem chart Ring Z 45762d12d7bb construction uses the P2 M Ground Theory Heights  Heights Section Quotient Local exists mul mem of mem chart Ring Z 45762d12d7bb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotLocal.lean#L24-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PSectionQuotLocal.lean#L24-L48

import Mathlib
import Definitions.hex_5f.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertPointLengthSteps
import Definitions.hex_72.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionQuotFinite
import Definitions.hex_6e.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSectionQuotLocal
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
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.SectionQuotientLocal
variable {T : Type} {K' : Type} [Field K'] (y : (Σ _ : Unit, T) → K')

theorem P2M_GroundTheory_Heights__Heights_SectionQuotientLocal_exists_mul_mem_of_mem_chartRingZ_45762d12d7bb (m : Ideal (curveRing y)) (hm : m.IsPrime) (t : T)
    (h : ∀ u : T, ∃ a b : curveRing y, b ∉ m ∧ (b : K') * (y ⟨(), u⟩ / y ⟨(), t⟩) = a)
    {z : K'} (hz : z ∈ chartRingZ y (fun _ => t)) :
    ∃ a b : curveRing y, b ∉ m ∧ (b : K') * z = a := by sorry

alias «GroundTheory».«Heights₂».«Heights».«SectionQuotientLocal».«exists_mul_mem_of_mem_chartRingZ» := P2M_GroundTheory_Heights__Heights_SectionQuotientLocal_exists_mul_mem_of_mem_chartRingZ_45762d12d7bb
