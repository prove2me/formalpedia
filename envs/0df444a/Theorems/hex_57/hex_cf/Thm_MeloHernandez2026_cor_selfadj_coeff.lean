-- Prove2me | Theorems.hex_57.hex_cf.Thm_MeloHernandez2026_cor_selfadj_coeff
-- name    : MeloHernandez2026.cor_selfadj_coeff
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:35:09.411193+00:00
-- url     : https://prove2.me/theorems/57cfabab-3a74-5b63-81a6-2ca2a3ed05be
-- title:
--   Corollary 3(3): if x* = x and every x_g (g in H) is idempotent in R then sum_(g in H, g != e) x_g = 0
-- statement:
--   Under Corollary 2, if x* = x and x_g^2 = x_g for all g in H, then the sum over g in H, g != e of x_g is 0.
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Corollary 3, item 3

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem cor_selfadj_coeff {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x) (hs : gStar x = x)
    (hidem : ∀ g ∈ H, x.coeff g * x.coeff g = x.coeff g) :
    ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g = 0 := by
  sorry

end MeloHernandez2026
