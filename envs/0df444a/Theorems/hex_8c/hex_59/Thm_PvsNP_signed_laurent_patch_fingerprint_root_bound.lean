-- Prove2me | Theorems.hex_8c.hex_59.Thm_PvsNP_signed_laurent_patch_fingerprint_root_bound
-- name    : PvsNP.signed_laurent_patch_fingerprint_root_bound
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T18:10:06.794952+00:00
-- url     : https://prove2.me/theorems/8c59832d-21f2-5820-bdd6-22cd47d712aa
-- title:
--   A signed Laurent patch has at most interval-width many false fingerprints
-- statement:
--   If the support of a nonzero Laurent polynomial over a field lies in a signed address interval, it can evaluate to zero at at most the interval width many distinct nonzero field elements.
-- source:
--   Ordinary univariate root bound after shifting the signed Laurent support.

import Mathlib

theorem PvsNP.signed_laurent_patch_fingerprint_root_bound {K : Type} [Field K] (p : LaurentPolynomial K) (lo hi : ℤ) (seeds : Finset K)
    (nonzero : p ≠ 0) (range : ∀ a ∈ p.coeff.support, lo ≤ a ∧ a ≤ hi) :
    open Classical in
      (seeds.filter (fun x => ∃ real : x ≠ 0,
        LaurentPolynomial.eval₂ (RingHom.id K) (Units.mk0 x real) p = 0)).card ≤ (hi - lo).toNat := by sorry
