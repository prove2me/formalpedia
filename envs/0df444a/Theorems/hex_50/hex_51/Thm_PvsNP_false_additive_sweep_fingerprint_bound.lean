-- Prove2me | Theorems.hex_50.hex_51.Thm_PvsNP_false_additive_sweep_fingerprint_bound
-- name    : PvsNP.false_additive_sweep_fingerprint_bound
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-05T02:45:38.079371+00:00
-- url     : https://prove2.me/theorems/50518d5e-1056-577d-a71c-6733af469c0a
-- title:
--   A false aligned additive guard has fewer passing field samples than its word length
-- statement:
--   Take equal-length finite words of coefficients in a field. Encode each as the polynomial having its letters as consecutive coefficients, then add those polynomials. If the pointwise sum is nonzero at any position, fewer distinct field elements than the common word length make the summed polynomial evaluate to zero.
-- source:
--   Polynomial fingerprints for words: Daniel König and Markus Lohrey, Parallel Identity Testing for Skew Circuits with Big Powers and Applications, https://arxiv.org/abs/1502.04545 .

import Mathlib

open scoped BigOperators

theorem PvsNP.false_additive_sweep_fingerprint_bound {F I : Type} [Field F] [DecidableEq F] (streams : Finset I) (w : I → List F)
    (length : ℕ) (aligned : ∀ i ∈ streams, (w i).length = length) (seeds : Finset F)
    (invalid : ∃ t < length, (∑ i ∈ streams, ((w i)[t]?).getD 0) ≠ 0) :
    let code := fun u : List F =>
      u.foldr (fun a p => Polynomial.C a + Polynomial.X * p) (0 : Polynomial F)
    (seeds.filter fun seed => (∑ i ∈ streams, code (w i)).eval seed = 0).card < length := by sorry
