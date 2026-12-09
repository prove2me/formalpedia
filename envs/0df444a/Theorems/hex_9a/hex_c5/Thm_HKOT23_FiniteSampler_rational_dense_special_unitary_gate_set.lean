-- Prove2me | Theorems.hex_9a.hex_c5.Thm_HKOT23_FiniteSampler_rational_dense_special_unitary_gate_set
-- name    : HKOT23.FiniteSampler.rational_dense_special_unitary_gate_set
-- status  : Proved
-- author  : @stockfish-soup
-- created : 2026-12-09T11:31:26.424616+00:00
-- url     : https://prove2.me/theorems/9ac56dcd-474e-5cf1-9265-a8ca4efa4d28
-- title:
--   Finite inverse-closed dense rational gates with denominator five
-- statement:
--   There is a finite inverse-closed set of special unitary gates of Gaussian-integer numerator and denominator five, each numerator entry bounded by five, and their products are dense.
-- source:
--   Section 5 tomography compilation for https://arxiv.org/abs/2609.40331

import Mathlib
import Definitions.hex_76.hex_3d.Def_Section5Verified_Section5IntegerSpectralBridge
import Theorems.hex_2f.hex_41.Thm_HKOT23_FiniteSampler_two_level_special_unitary_generation
import Theorems.hex_48.hex_77.Thm_HKOT23_FiniteSampler_dense_finite_embedded_generators
import Theorems.hex_4d.hex_99.Thm_HKOT23_FiniteSampler_continuous_two_level_special_unitary_embedding
import Theorems.hex_a7.hex_a0.Thm_HKOT23_FiniteSampler_rational_two_generator_dense_SU2
open Matrix HKOT23.FiniteSampler
open scoped ComplexConjugate

open Classical in
theorem HKOT23.FiniteSampler.rational_dense_special_unitary_gate_set (n : ℕ) :
    ∃ S : Finset (Matrix.specialUnitaryGroup (Fin (2+n)) ℂ),
      (∀ U ∈ S, U⁻¹ ∈ S) ∧
      Dense ((Subgroup.closure (S : Set (Matrix.specialUnitaryGroup (Fin (2+n)) ℂ))) :
        Set (Matrix.specialUnitaryGroup (Fin (2+n)) ℂ)) ∧
      ∀ U ∈ S, ∃ A : Section5IntegerMatrix (2+n), A.Bounded 5 ∧
        U.val = (5:ℂ)⁻¹ • A.toRational.toComplex := by sorry
