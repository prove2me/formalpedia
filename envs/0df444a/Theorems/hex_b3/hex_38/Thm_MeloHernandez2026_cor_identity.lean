-- Prove2me | Theorems.hex_b3.hex_38.Thm_MeloHernandez2026_cor_identity
-- name    : MeloHernandez2026.cor_identity
-- status  : Proved
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T10:32:53.604701+00:00
-- url     : https://prove2.me/theorems/b338958c-0a49-5834-a1f5-b28ee77aa4ee
-- title:
--   Corollary 2: an idempotent x = x_e e + sum_(g in H, g != e) x_g g of RG satisfies (1 - x_e) x_e = sum_(g in H, g != e) x_g x_(g^-1)
-- statement:
--   Let R be a commutative ring, G a finite abelian group, H a subgroup, and x an idempotent of RG supported on H. Then (1 - x_e) x_e = sum over g in H, g != e of x_g x_(g^(-1)).
-- source:
--   F. D. de Melo-Hernández, C. A. Hernández-Melo and J. A. Dias de Mattos, On orthogonal complement ideals in involutive inner product algebras and applications to LCD group codes, arXiv:2612.26599 (2026), Corollary 2

import Definitions.hex_af.hex_05.Def_MeloHernandez2026_Defs
import Mathlib

namespace MeloHernandez2026

open MonoidAlgebra

theorem cor_identity {R G : Type*} [CommRing R] [CommGroup G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (x : MonoidAlgebra R G)
    (hsupp : ∀ g : G, g ∉ H → x.coeff g = 0) (hx : x * x = x) :
    (1 - x.coeff 1) * x.coeff 1 =
      ∑ g ∈ Finset.univ.filter (fun g => g ∈ H ∧ g ≠ 1), x.coeff g * x.coeff g⁻¹ := by
  sorry

end MeloHernandez2026
