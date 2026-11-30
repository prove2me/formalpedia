-- Prove2me | Theorems.hex_c8.hex_96.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_inv_of_isInvMat_f6143c19124d
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_inv_of_isInvMat_f6143c19124d
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:12:48.462193+00:00
-- url     : https://prove2.me/theorems/c8969324-9277-5c5b-bc9a-c25597e01249
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice exists inv of is Inv Mat f6143c19124d: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice exists inv of is Inv Ma
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice exists inv of is Inv Mat f6143c19124d construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice exists inv of is Inv Mat f6143c19124d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L75-L81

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_inv_of_isInvMat_f6143c19124d [DecidableEq J] {A : Matrix J J ℚ} (h : IsInvMat A) :
    ∃ A' : Matrix J J ℚ, A' * A = 1 ∧ A * A' = 1 := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«exists_inv_of_isInvMat» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_exists_inv_of_isInvMat_f6143c19124d
