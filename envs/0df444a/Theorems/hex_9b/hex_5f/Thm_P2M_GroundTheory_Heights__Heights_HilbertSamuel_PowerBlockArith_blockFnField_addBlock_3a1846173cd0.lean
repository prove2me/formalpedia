-- Prove2me | Theorems.hex_9b.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockArith_blockFnField_addBlock_3a1846173cd0
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockArith_blockFnField_addBlock_3a1846173cd0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T04:23:39.162139+00:00
-- url     : https://prove2.me/theorems/9b5fc54d-6a82-52ad-b926-7e763ebe68f7
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Arith block Fn Field add Block 3a1846173cd0: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Arith block Fn Field add Bloc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Arith block Fn Field add Block 3a1846173cd0 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Arith block Fn Field add Block 3a1846173cd0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockArith.lean#L16-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockArith.lean#L16-L45

import Mathlib
import Definitions.hex_14.hex_57.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockArith
import Definitions.hex_71.hex_a7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsCoordArithOfFnField
import Definitions.hex_f7.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockArith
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
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockArith
variable {K : Type} [Fintype K] {ι : K → Type}

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockArith_blockFnField_addBlock_3a1846173cd0 {Ω : Type} [Field Ω] [CharZero Ω] {y : (Σ k, ι k) → Ω} {a : K → ℤ} {m N : ℕ}
    {v : Fin N → Ω} (c : ∀ k, ι k) (hc : ∀ k, y ⟨k, c k⟩ ≠ 0) (hv : ∀ j, v j ∈ chartLat y a m) :
    blockFnField (addBlock y v) = blockFnField y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockArith».«blockFnField_addBlock» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockArith_blockFnField_addBlock_3a1846173cd0
