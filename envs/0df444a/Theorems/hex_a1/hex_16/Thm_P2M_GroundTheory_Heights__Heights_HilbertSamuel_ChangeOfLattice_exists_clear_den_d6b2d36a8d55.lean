-- Prove2me | Theorems.hex_a1.hex_16.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_clear_den_d6b2d36a8d55
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_clear_den_d6b2d36a8d55
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:07:29.926055+00:00
-- url     : https://prove2.me/theorems/a116fc84-76da-507b-ae69-5cda20fa7775
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice exists clear den d6b2d36a8d55: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice exists clear den d6b2d36a8d55
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice exists clear den d6b2d36a8d55 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice exists clear den d6b2d36a8d55 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L60-L70

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_clear_den_d6b2d36a8d55 (A : Matrix J J ℚ) : ∃ c : ℕ, c ≠ 0 ∧ ∀ i j, ∃ k : ℤ, (c : ℚ) * A i j = k := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«exists_clear_den» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_clear_den_d6b2d36a8d55
