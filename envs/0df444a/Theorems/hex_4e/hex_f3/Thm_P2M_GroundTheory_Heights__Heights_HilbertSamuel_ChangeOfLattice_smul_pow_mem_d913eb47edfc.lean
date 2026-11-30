-- Prove2me | Theorems.hex_4e.hex_f3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_smul_pow_mem_d913eb47edfc
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_smul_pow_mem_d913eb47edfc
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:14:34.189292+00:00
-- url     : https://prove2.me/theorems/4ef3e333-e9bb-4f67-8e4a-5f4ea5f345b1
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice smul pow mem d913eb47edfc: P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice smul pow mem d913eb47edfc
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice smul pow mem d913eb47edfc construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Change Of Lattice smul pow mem d913eb47edfc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L105-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PChangeOfLattice.lean#L105-L123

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

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_smul_pow_mem_d913eb47edfc {L M : Submodule ℤ Ω} {N : ℤ} (h : ∀ l ∈ L, N • l ∈ M) (n : ℕ) :
    ∀ s ∈ L ^ n, N ^ n • s ∈ M ^ n := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«ChangeOfLattice».«smul_pow_mem» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_smul_pow_mem_d913eb47edfc
