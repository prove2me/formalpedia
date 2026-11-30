-- Prove2me | Theorems.hex_77.hex_ce.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbertIncrement_component_intWeight_mem_b9cf5cbc71b8
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbertIncrement_component_intWeight_mem_b9cf5cbc71b8
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T03:19:27.390586+00:00
-- url     : https://prove2.me/theorems/77cec21a-6d90-4e9a-921a-871b7b4e6cb4
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Hilbert Increment component int Weight mem b9cf5cbc71b8: P2 M Ground Theory Heights  Heights Hilbert Samuel Hilbert Increment component int Weight me
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Hilbert Increment component int Weight mem b9cf5cbc71b8 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Hilbert Increment component int Weight mem b9cf5cbc71b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbertIncrement.lean#L49-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PHilbertIncrement.lean#L49-L85

import Mathlib
import Definitions.hex_95.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsHilbert
import Definitions.hex_7d.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ColonSpanSingletonEqOfNotMem
import Definitions.hex_2d.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PHilbExactDivide
import Definitions.hex_73.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PHilbertIncrement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial GroundTheory.Heights₂.Heights.NumbersDVR
noncomputable section
universe u
open GroundTheory.Heights₂.Heights.HilbertSamuel.HilbertIncrement
variable {K : Type} [DecidableEq K] {ι : K → Type} {F : Type u} [Field F]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbertIncrement_component_intWeight_mem_b9cf5cbc71b8 {J : Ideal (MRing ι F)} (hJ : IsMultiHomogIdeal J)
    {f : MRing ι F} (hf : f ∈ J) (m : K → ℤ) :
    weightedHomogeneousComponent (intWeight (ι := ι)) m f ∈ J := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«HilbertIncrement».«component_intWeight_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_HilbertIncrement_component_intWeight_mem_b9cf5cbc71b8
