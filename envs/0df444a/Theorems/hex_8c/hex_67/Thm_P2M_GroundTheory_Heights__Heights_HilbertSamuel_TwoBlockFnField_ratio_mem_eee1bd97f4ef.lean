-- Prove2me | Theorems.hex_8c.hex_67.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_ratio_mem_eee1bd97f4ef
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_ratio_mem_eee1bd97f4ef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:17:37.530539+00:00
-- url     : https://prove2.me/theorems/8c67f119-4796-5050-95f6-82f46d0b840c
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Fn Field ratio mem eee1bd97f4ef: P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Fn Field ratio mem eee1bd97f4ef
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Fn Field ratio mem eee1bd97f4ef construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Two Block Fn Field ratio mem eee1bd97f4ef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockFnField.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PTwoBlockFnField.lean#L12-L14

import Mathlib
import Definitions.hex_6a.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsTwoBlockFnField
import Definitions.hex_de.hex_80.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_StepTStA
import Definitions.hex_4a.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PTwoBlockFnField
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.ChartRestriction.G.AI.I4
noncomputable section

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_ratio_mem_eee1bd97f4ef {Ω : Type} [Field Ω] [CharZero Ω] {κ : Type} [Fintype κ] (x : Ix κ → Ω)
    (p q : Ix κ) : x p / x q ∈ blockFnField (ι := GlobalTheory κ) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«TwoBlockFnField».«ratio_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_TwoBlockFnField_ratio_mem_eee1bd97f4ef
