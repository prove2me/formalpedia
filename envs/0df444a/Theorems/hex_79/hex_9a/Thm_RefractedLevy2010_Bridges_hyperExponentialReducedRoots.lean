-- Prove2me | Theorems.hex_79.hex_9a.Thm_RefractedLevy2010_Bridges_hyperExponentialReducedRoots
-- name    : RefractedLevy2010.Bridges.hyperExponentialReducedRoots
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T14:02:14.295899+00:00
-- url     : https://prove2.me/theorems/799ac5b2-904b-534a-ba8c-1455fed5c640
-- title:
--   Normalize the hyperexponential root equation between poles
-- statement:
--   Divide the excess Laplace exponent by the nonzero argument; the resulting derivative is the positive sum of reciprocal squares.
-- source:
--   Kyprianou and Loeffen (2010), support for Lemma 12 and Proposition 15.

import Mathlib
import Definitions.hex_13.hex_2a.Def_RefractedLevy2010_Model

open Set RefractedLevy2010
open scoped BigOperators
noncomputable section

theorem RefractedLevy2010.Bridges.hyperExponentialReducedRoots {n : ℕ} (c l q : ℝ) (A α : Fin (n+1) → ℝ)
    (hA : ∀ i, 0 < A i) (hl : 0 < l) (hq : 0 < q) (hsum : ∑ i, A i = 1)
    (t : ℝ) (ht : t ≠ 0) (hp : ∀ i, t ≠ -α i) :
    let F (s : ℝ) := c-l*(∑ i,A i/(α i+s))-q/s
    hyperExponent c l A α t-q = t * F t ∧
    HasDerivAt F (l*(∑ i,A i/(α i+t)^2)+q/t^2) t ∧
    0 < l*(∑ i,A i/(α i+t)^2)+q/t^2  := by sorry
