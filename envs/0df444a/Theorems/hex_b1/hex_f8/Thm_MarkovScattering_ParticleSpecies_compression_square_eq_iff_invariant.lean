-- Prove2me | Theorems.hex_b1.hex_f8.Thm_MarkovScattering_ParticleSpecies_compression_square_eq_iff_invariant
-- name    : MarkovScattering.ParticleSpecies.compression_square_eq_iff_invariant
-- status  : Proved
-- author  : @jleeg
-- created : 2026-11-30T04:22:03.725931+00:00
-- url     : https://prove2.me/theorems/b1f89a38-f249-57a2-a54c-529874c3d7b2
-- title:
--   Two-insertion closure characterizes an invariant measured subspace
-- statement:
--   For an isometric embedding $E$ and Hermitian $T$, compression commutes with squaring exactly when $TE=E(E^*TE)$. This tests the closure of a chosen measured subspace.
-- source:
--   https://github.com/gahljust/markov-scattering-proofs/blob/18240441a036a321cbd5009628ec1ff3f990ac4f/original-lean-4.24/MarkovScattering/ParticleSpeciesSameMode.lean#L61-L67

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.Hermitian
open Matrix
open scoped Matrix ComplexOrder

variable {X V : Type*} [Fintype X] [Fintype V] [DecidableEq X] [DecidableEq V]

theorem MarkovScattering.ParticleSpecies.compression_square_eq_iff_invariant (E : Matrix X V ℂ) (T : Matrix X X ℂ)
    (hE : Eᴴ * E = 1) (hT : T.IsHermitian) :
    Eᴴ * (T * T) * E = (Eᴴ * T * E) * (Eᴴ * T * E) ↔
      T * E = E * (Eᴴ * T * E) := by sorry
