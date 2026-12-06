-- Prove2me | Theorems.hex_67.hex_e9.Thm_PvsNP_additive_phase_patch_residue_composition
-- name    : PvsNP.additive_phase_patch_residue_composition
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:07:23.70648+00:00
-- url     : https://prove2.me/theorems/67e939f7-493a-5645-9442-d3961338e277
-- title:
--   Additive tape patches compose after aggregating address classes
-- statement:
--   An instruction first adds a value to the scanned cell then moves by a signed displacement. Aggregate the exact patch by an additive map of addresses. The aggregation of a concatenation is the left aggregate plus the right aggregate shifted by the image of the left displacement.
-- source:
--   A tape patch is a Laurent polynomial, with translation represented by a Laurent monomial. Compare König and Lohrey, https://arxiv.org/abs/1502.04545.

import Mathlib

theorem PvsNP.additive_phase_patch_residue_composition {R M : Type} [CommSemiring R] [AddMonoid M]
    (addressMap : ℤ →+ M) (u v : List (ℤ × R)) :
    let summarize := fun (word : List (ℤ × R)) =>
      AddMonoidAlgebra.mapDomainRingHom R addressMap
        (word.foldr (fun a p => LaurentPolynomial.C a.2 + LaurentPolynomial.T a.1 * p) 0)
    summarize (u ++ v) = summarize u +
      AddMonoidAlgebra.single (addressMap ((u.map Prod.fst).sum)) 1 * summarize v := by sorry
