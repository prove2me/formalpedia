-- Prove2me | Theorems.hex_67.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_sum_single_apply_e64bdc5bb3d5
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_sum_single_apply_e64bdc5bb3d5
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:11:46.085791+00:00
-- url     : https://prove2.me/theorems/676c809e-45f2-55f2-89d8-08fe1fbe39dd
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul sum single apply e64bdc5bb3d5: P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul sum single apply e64bdc5bb3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul sum single apply e64bdc5bb3d5 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Section Bounded Mul sum single apply e64bdc5bb3d5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L46-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PSectionBoundedMul.lean#L46-L56

import Mathlib
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Definitions.hex_91.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionBoundedMul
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionBoundedMul
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
omit [Fintype K]
open Classical

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_sum_single_apply_e64bdc5bb3d5 (k' : K) (j : ι k') (b : ℕ) (k : K) :
    ∑ i, (Finsupp.single (⟨k', j⟩ : Σ k, ι k) b) ⟨k, i⟩ = if k' = k then b else 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«SectionBoundedMul».«sum_single_apply» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_sum_single_apply_e64bdc5bb3d5
