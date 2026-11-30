-- Prove2me | Theorems.hex_75.hex_e4.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_divCycle_eq_of_unit_mul_sub_mem_e9005f30e709
-- name    : P2M_GroundTheory_Heights__Heights_NumbersDVR_divCycle_eq_of_unit_mul_sub_mem_e9005f30e709
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-25T04:09:56.089954+00:00
-- url     : https://prove2.me/theorems/75e4e5a7-23fc-461d-9774-85865673c454
-- title:
--   P2 M Ground Theory Heights  Heights Numbers DVR div Cycle eq of unit mul sub mem e9005f30e709: P2 M Ground Theory Heights  Heights Numbers DVR div Cycle eq of unit mul sub mem e9005f30e709
-- statement:
--   The P2 M Ground Theory Heights  Heights Numbers DVR div Cycle eq of unit mul sub mem e9005f30e709 construction uses the P2 M Ground Theory Heights  Heights Numbers DVR div Cycle eq of unit mul sub mem e9005f30e709 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinVertDivIff.lean#L127-L170
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/DiscreteValuationNumbers/PTwinVertDivIff.lean#L127-L170

import Mathlib
import Definitions.hex_6d.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ImportsMoreFurther
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_95.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_IsVerticalDivOfIsVerticalDivisor
import Definitions.hex_f2.hex_e4.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PMinimalPrimeMultiHomog
import Definitions.hex_22.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PCutByForm
import Definitions.hex_53.hex_ea.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PRepresentative
import Definitions.hex_3f.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_MemMinimalPrimesOfDivCycleNeZero
import Definitions.hex_2c.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PTwinVertDivIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
variable {K : Type*} {ι : K → Type*} {R : Type*} [CommRing R]

theorem P2M_GroundTheory_Heights__Heights_NumbersDVR_divCycle_eq_of_unit_mul_sub_mem_e9005f30e709 {P W : Ideal (MRing ι R)} (hW : W.IsPrime) {f g u v : MRing ι R}
    (hu : u ∉ W) (hv : v ∉ W) (h : u * f - v * g ∈ P) : divCycle P f W = divCycle P g W := by sorry

alias «GroundTheory».«Heights₂».«Heights».«NumbersDVR».«divCycle_eq_of_unit_mul_sub_mem» := P2M_GroundTheory_Heights__Heights_NumbersDVR_divCycle_eq_of_unit_mul_sub_mem_e9005f30e709
