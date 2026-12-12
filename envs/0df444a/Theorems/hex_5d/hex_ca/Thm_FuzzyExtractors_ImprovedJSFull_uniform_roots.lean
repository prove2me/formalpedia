-- Prove2me | Theorems.hex_5d.hex_ca.Thm_FuzzyExtractors_ImprovedJSFull_uniform_roots
-- name    : FuzzyExtractors.ImprovedJSFull.uniform_roots
-- status  : Proved
-- author  : @Jie Luo
-- created : 2026-12-12T04:59:01.273813+00:00
-- url     : https://prove2.me/theorems/5dca490c-568a-5c03-a9c0-028c1de28dd6
-- title:
--   Uniform binary-seeded root extraction over all finite fields with failure probability at most one half
-- statement:
--   Let $P$ be a polynomial of natural degree at most $s$ over a presented finite field with $q$ elements. Let $b$ be the binary length of $q$. There is a uniform deterministic polynomial-time seeded algorithm with the following properties.
--
--   * For every bit string, a success flag certifies a duplicate-free list of exactly the field roots of $P$.
--   * Under a uniform seed of $80(s+1)^2(2b)$ bits, the probability of failure is at most $1/2$.
--
--   The algorithm uses the field presentation and dense coefficient lists, and $s$ is unary. The result covers all characteristics, and takes the zero polynomial to have an empty list of roots in accordance with Polynomial.roots. The probability statement uses a finite count of binary strings and does not assume an oracle for sampling field elements.
-- source:
--   Auxiliary randomized algorithm for Step 4 of Construction 5, Theorem 6.1, Dodis et al., https://arxiv.org/pdf/cs/0602007, pp. 21–22, refining https://prove2.me/theorems/45431025-06c5-55a0-9abb-238b6ee44f62. The quantitative finite-seed bound and machine implementation are specific to this formalization.

import Mathlib
import Definitions.hex_04.hex_1b.Def_FuzzyExtractors_ImprovedJSFull_Uniform
open FuzzyExtractors.ImprovedJSFull.Uniform FuzzyExtractors.ImprovedJSFull Polynomial

theorem FuzzyExtractors.ImprovedJSFull.uniform_roots :
    ∃ f : ∀ w : W, Polynomial w.F × ℕ × Bits → Bool × List w.F,
      Eff (poly ⊗ₑ uN ⊗ₑ str) (bit ⊗ₑ lst elt) f ∧
      ∀ (w : W) (p : Polynomial w.F) (s : ℕ), p.natDegree ≤ s →
      let b := (Fintype.card w.F).size
      let n := 80*(s+1)*(s+1)*(b+b)
      ((∑ v : Fin n → Bool, if (f w (p,s,List.ofFn v)).1 = false then (1:ℝ) else 0) /
        (2:ℝ)^n ≤ 1/2) ∧
      ∀ v : Bits, (f w (p,s,v)).1 = true →
        (f w (p,s,v)).2.Nodup ∧ (f w (p,s,v)).2.toFinset = p.roots.toFinset := by sorry
