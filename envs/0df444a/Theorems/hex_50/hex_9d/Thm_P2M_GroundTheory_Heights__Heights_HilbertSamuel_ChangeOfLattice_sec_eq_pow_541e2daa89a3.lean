-- Prove2me | Theorems.hex_50.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_sec_eq_pow_541e2daa89a3
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_sec_eq_pow_541e2daa89a3
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:06:45.823114+00:00
-- url     : https://prove2.me/theorems/509dcb7e-5ab9-50eb-b640-4751793d44d3
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice sec eq pow 541e2daa89a3: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice sec eq pow 541e2daa89a3
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice sec eq pow 541e2daa89a3 construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice sec eq pow 541e2daa89a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L89-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L89-L97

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_sec_eq_pow_541e2daa89a3 (x : J → Ω) (n : ℕ) : sec ℤ x n = Submodule.span ℤ (Set.range x) ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«sec_eq_pow» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_sec_eq_pow_541e2daa89a3
