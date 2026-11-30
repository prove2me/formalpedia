-- Prove2me | Theorems.hex_74.hex_6b.Thm_P2M_GroundTheory_Variant__N1_exists_smul_mem_hermitianLattice_4433e5b4f214
-- name    : P2M_GroundTheory_Variant__N1_exists_smul_mem_hermitianLattice_4433e5b4f214
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:13.60923+00:00
-- url     : https://prove2.me/theorems/746bf999-6c87-4abc-9583-5f31ebb0f89e
-- title:
--   P2 M Ground Theory Variant  N1 exists smul mem hermitian Lattice 4433e5b4f214: P2 M Ground Theory Variant  N1 exists smul mem hermitian Lattice 4433e5b4f214
-- statement:
--   The P2 M Ground Theory Variant  N1 exists smul mem hermitian Lattice 4433e5b4f214 construction uses the P2 M Ground Theory Variant  N1 exists smul mem hermitian Lattice 4433e5b4f214 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/ExistsSmulMemHermitianLattice.lean#L8-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/PowerSubgroups/CountableNeighbourhoods/ExistsSmulMemHermitianLattice.lean#L8-L36

import Mathlib
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_b2.hex_25.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_ExistsSmulMemHermitianLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Variant₂ GroundTheory.Variant₂.N1
open NumberField

theorem P2M_GroundTheory_Variant__N1_exists_smul_mem_hermitianLattice_4433e5b4f214 {K : Type} [Field K] [NumberField K] {i : ℕ}
    (X : GroundTheory.Heights₂.Heights.HermLattice K i) (v : Fin i → K) :
    ∃ (c : NumberField.RingOfIntegers K), c ≠ 0 ∧ c • v ∈ X.lattice := by sorry

alias «GroundTheory».«Variant₂».«N1».«exists_smul_mem_hermitianLattice» := P2M_GroundTheory_Variant__N1_exists_smul_mem_hermitianLattice_4433e5b4f214
