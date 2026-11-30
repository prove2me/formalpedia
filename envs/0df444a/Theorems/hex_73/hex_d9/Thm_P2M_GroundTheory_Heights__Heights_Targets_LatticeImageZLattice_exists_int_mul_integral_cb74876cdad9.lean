-- Prove2me | Theorems.hex_73.hex_d9.Thm_P2M_GroundTheory_Heights__Heights_Targets_LatticeImageZLattice_exists_int_mul_integral_cb74876cdad9
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LatticeImageZLattice_exists_int_mul_integral_cb74876cdad9
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:29.016136+00:00
-- url     : https://prove2.me/theorems/73d9b2ff-a40e-556d-9014-0039a9adc562
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lattice Image ZLattice exists int mul integral cb74876cdad9: P2 M Ground Theory Heights  Heights Targets Lattice Image ZLattice exists int mul integral cb74
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lattice Image ZLattice exists int mul integral cb74876cdad9 construction uses the P2 M Ground Theory Heights  Heights Targets Lattice Image ZLattice exists int mul integral cb74876cdad9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLatticeImageZLattice.lean#L9-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PLatticeImageZLattice.lean#L9-L25

import Mathlib
import Definitions.hex_49.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsLatticeImageZLattice
import Definitions.hex_e6.hex_05.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLatticeImageZLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open NumberField NumberField.mixedEmbedding

theorem P2M_GroundTheory_Heights__Heights_Targets_LatticeImageZLattice_exists_int_mul_integral_cb74876cdad9 {F : Type} [Field F] [NumberField F]
    (L : AddSubgroup F) (hfg : L.FG) : ∃ N : ℤ, N ≠ 0 ∧ ∀ x ∈ L, IsIntegral ℤ (N • x) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LatticeImageZLattice».«exists_int_mul_integral» := P2M_GroundTheory_Heights__Heights_Targets_LatticeImageZLattice_exists_int_mul_integral_cb74876cdad9
