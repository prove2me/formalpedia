-- Prove2me | Theorems.hex_d1.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_blockNonzero_sigma_8db15361a0fa
-- name    : P2M_GroundTheory_Heights__Heights_blockNonzero_sigma_8db15361a0fa
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T23:32:23.636904+00:00
-- url     : https://prove2.me/theorems/d14ee94e-a81f-4b05-b947-e52467b2c2f3
-- title:
--   P2 M Ground Theory Heights  Heights block Nonzero sigma 8db15361a0fa: P2 M Ground Theory Heights  Heights block Nonzero sigma 8db15361a0fa
-- statement:
--   The P2 M Ground Theory Heights  Heights block Nonzero sigma 8db15361a0fa construction uses the P2 M Ground Theory Heights  Heights block Nonzero sigma 8db15361a0fa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/Comparison.lean#L192-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightsOfSets/Comparison.lean#L192-L197

import Mathlib
import Definitions.hex_f3.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_FiniteSupportHeight
import Definitions.hex_c8.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Comparison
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
open MvPolynomial NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ}
omit [Fintype ι] [DecidableEq ι]

theorem P2M_GroundTheory_Heights__Heights_blockNonzero_sigma_8db15361a0fa {x : Cone n (AlgebraicClosure ℚ)} (hx : BlockNonzero x)
    (σ : coordField x →+* ℂ) : BlockNonzero (fun k i ↦ σ (coordVec x k i)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«blockNonzero_sigma» := P2M_GroundTheory_Heights__Heights_blockNonzero_sigma_8db15361a0fa
