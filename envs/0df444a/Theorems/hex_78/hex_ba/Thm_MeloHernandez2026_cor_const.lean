-- Prove2me | Theorems.hex_78.hex_ba.Thm_MeloHernandez2026_cor_const
-- name    : MeloHernandez2026.cor_const
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:33:39.562559+00:00
-- url     : https://prove2.me/theorems/78ba258a-1f1c-533d-9387-22970d2e576a
-- title:
--   Corollary 3(1): if all coefficients of the idempotent x on H equal a unit alpha, then |H| is a unit and alpha = |H|^(-1)
-- statement:
--   Under Corollary 2, if x_g = alpha for every g in H and alpha is a unit of R, then |H| is a unit of R and alpha |H| = 1.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Corollary 3, item 1

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem cor_const {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x) (α : R) (hα : IsUnit α)
    (hconst : ∀ g ∈ H, x.coeff g = α) :
    IsUnit ((Nat.card H : ℕ) : R) ∧ α * (Nat.card H : R) = 1 := by
  sorry

end MeloHernandez2026
