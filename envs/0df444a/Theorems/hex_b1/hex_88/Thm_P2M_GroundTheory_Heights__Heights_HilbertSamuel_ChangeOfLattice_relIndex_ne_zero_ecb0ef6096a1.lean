-- Prove2me | Theorems.hex_b1.hex_88.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_relIndex_ne_zero_ecb0ef6096a1
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_relIndex_ne_zero_ecb0ef6096a1
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:18:31.711159+00:00
-- url     : https://prove2.me/theorems/b188f136-8cd4-50f3-b669-afbaacfd2113
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice rel Index ne zero ecb0ef6096a1: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice rel Index ne zero ecb0ef6096a1
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice rel Index ne zero ecb0ef6096a1 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice rel Index ne zero ecb0ef6096a1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L125-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L125-L140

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_relIndex_ne_zero_ecb0ef6096a1 {H K : Submodule ℤ Ω} (hK : K.FG) {N : ℤ} (hN : N ≠ 0) (h : ∀ k ∈ K, N • k ∈ H) :
    H.toAddSubgroup.relIndex K.toAddSubgroup ≠ 0 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«relIndex_ne_zero» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_relIndex_ne_zero_ecb0ef6096a1
