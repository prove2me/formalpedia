-- Prove2me | Theorems.hex_84.hex_74.Thm_LonelyRunnerConjecture_tree_resistant_pair_sum_certificate
-- name    : LonelyRunnerConjecture.tree_resistant_pair_sum_certificate
-- status  : Open
-- author  : @Gonçalo Perdigão
-- created : 2026-11-29T01:04:19.930165+00:00
-- url     : https://prove2.me/theorems/84744bbd-d32f-53a2-8d3a-6eaab2d6760b
-- title:
--   Distinct pair-sum witnesses after rational shifts and spanning-tree exclusion counts
-- statement:
--   Let $k\ge13$, $n=k+1$, and let $0<v_1<\cdots<v_k$ have gcd one. Assume that each $d\in[2,n]$ divides a speed and that the sum of the subset gcds is at most $\binom n2^{k-1}$. A time is a witness if every speed is at distance at least $1/n$ from the nearest integer.
--
--   Assume that no witness occurs at $b/(2v_j)$ or at any of the times
--   $$
--   a/d+b/(s v_j)+c/(s v_l),\qquad 1\le d,s\le n,\quad 0\le a<d,\quad 0\le b,c<s.
--   $$
--
--   For an anchor speed $m$ consider $t_a=(na+1)/(nm)$ for $0\le a<m$. Let $W$ be the whole index set or a fiber of $\gcd(a,m)$, and let $B_i$ be the indices of $W$ for which $\|v_i t_a\|<1/n$. Assume that, for every anchor, every such $W$ and every spanning tree $T$ on the speeds,
--   $$
--   |W|\le \sum_i |B_i|-\sum_{\{i,j\}\in T}|B_i\cap B_j|.
--   $$
--   Prove that a witness exists on a grid of denominator $v_x+v_y$ for some $x<y$. All residues at the two allowed endpoints count as witnesses. This is an open subproblem for primitive speed vectors surviving the stated arithmetic and counting tests.
-- source:
--   Open subproblem of https://prove2.me/theorems/4773f2e8-3e62-590f-b9e2-d7e09257c505. The pair-sum formulation is also given in A. Abaee, Theorem 3.2, https://www.preprints.org/manuscript/202611.1941. The counting bound is D. Hunter, An upper bound for the probability of a union, J. Appl. Probab. 13 (1976), 597–603. The bounded two-displacement and gcd-fiber tests are the conditions of this reduction.

import Mathlib

namespace LonelyRunnerConjecture

theorem tree_resistant_pair_sum_certificate (k : ℕ) (hk : 13 ≤ k)
    (v : Fin k → ℕ) (hpos : ∀ i, 0 < v i) (horder : StrictMono v)
    (hgcd : Finset.univ.gcd v = 1)
    (hsum : (∑ A ∈ (Finset.univ : Finset (Fin k)).powerset, A.gcd v) ≤
      Nat.choose (k + 1) 2 ^ (k - 1))
    (hdiv : ∀ d : ℕ, 2 ≤ d → d ≤ k + 1 → ∃ i, d ∣ v i)
    (hshift : ∀ (j l : Fin k) (d s : ℕ), 0 < d → d ≤ k + 1 → 0 < s → s ≤ k + 1 →
      ∀ (a : Fin d) (b c : Fin s), ∃ i : Fin k,
        let D := d * s * v j * v l
        let z := a.val * s * v j * v l + b.val * d * v l + c.val * d * v j
        let r := ((z % D) * v i) % D
        (k + 1) * r < D ∨ k * D < (k + 1) * r)
    (hdiag : ∀ (j : Fin k) (b : Fin (2 * v j)), ∃ i : Fin k,
      let D := 2 * v j
      let r := (b.val * v i) % D
      (k + 1) * r < D ∨ k * D < (k + 1) * r)
    (htree : ∀ (j : Fin k) (g : ℕ) (σ : Equiv.Perm (Fin k)) (p : Fin k → Fin k),
      (∀ i : Fin k, 0 < i.val → p i < i) →
      let W := (Finset.univ : Finset (Fin (v j))).filter (fun a =>
        g = 0 ∨ a.val.gcd (v j) = g)
      let B (i : Fin k) := W.filter (fun a =>
        let r := (((k + 1) * a.val + 1) * v i) % ((k + 1) * v j)
        r < v j ∨ k * v j < r)
      W.card ≤ ∑ i : Fin k, (if i.val = 0 then B (σ i) else B (σ i) \ B (σ (p i))).card) :
    ∃ x y : Fin k, x < y ∧ ∃ b : Fin (v x + v y), ∀ i : Fin k,
      let D := v x + v y
      let R := (b.val * v i) % D
      D ≤ (k + 1) * R ∧ (k + 1) * R ≤ k * D := by sorry

end LonelyRunnerConjecture
