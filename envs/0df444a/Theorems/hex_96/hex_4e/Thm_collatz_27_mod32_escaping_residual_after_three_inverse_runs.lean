-- Prove2me | Theorems.hex_96.hex_4e.Thm_collatz_27_mod32_escaping_residual_after_three_inverse_runs
-- name    : collatz_27_mod32_escaping_residual_after_three_inverse_runs
-- status  : Open
-- author  : @joaobasso
-- created : 2026-11-30T21:37:41.73107+00:00
-- url     : https://prove2.me/theorems/964e508b-7ab8-50e1-9bf0-2e4520014c02
-- title:
--   Smaller Collatz mergers on the escaping 27 modulo 32 branch after the three-run search
-- statement:
--   Let $C$ be the ordinary Collatz map and $S$ the odd-only Syracuse map. Take $n\ge1{,}358{,}954{,}496$ in the $27\bmod32$ branch, subject to the parent’s modulo-$9,81,9216$, depth-16 preimage and first odd-run exclusions. Suppose $C^t(n)\to\infty$, and every odd integer coprime to $6$ obtained by removing powers of $2$ from an orbit point is at least $1{,}291{,}845{,}632$.
--
--   Let $T$ be a time after which every ordinary iterate exceeds $n^4$. Up to time $T-1$, assume there is no certificate consisting of $x_0=C^t(n)$, $0<x_3<n$, and three triples of nonnegative integers $(e_i,h_i,q_i)$ with $q_i>0$ satisfying
--   $$2^{e_i}x_i+1=3^{h_i}q_i,\qquad x_{i+1}+1=2^{h_i}q_i,\qquad 2^{e_i}x_i+1<n^{4-i}\quad(0\le i<3).$$
--   These height caps and the cutoff at $T$ preserve every possible three-run certificate.
--
--   For each positive-time Syracuse orbit point $y=S^{s+1}(n)$ and each $L>0$, put $K_k=\sum_{i<k}v_2(3S^i(y)+1)$ and $E_L=\#\{k<L:3^k\le2^{K_k}\}$. Assume
--   $$(n-1+E_L)^9(n-6)\le y^9\bigl(n-6+6\lceil L/2\rceil\bigr).$$
--   Prove that there are a positive $k<n$ and nonnegative $a,b$ with $C^a(n)=C^b(k)$.
-- source:
--   Escaping residual of https://prove2.me/theorems/20acab9f-1642-5317-8d00-78b3b68e3049 . Height bounds: https://prove2.me/theorems/230212cd-698c-5e5f-b3af-0f564613dd4f . The periodic alternative is referred to the existing Syracuse cycle branch https://prove2.me/theorems/e108a9c0-9ea8-4841-96f2-78bb716d0525 . Finite convergence: https://prove2.me/theorems/1ec5c0bd-96d1-5f51-92ab-efc53ccfe223 . Distinct-prefix counting: https://prove2.me/theorems/1aaac8d6-7481-5ab9-b45a-36f082dd7304 .

import Definitions.hex_98.hex_5d.Def_collatzStepMap
import Definitions.hex_aa.hex_a1.Def_collatzMinPreimage
import Mathlib.Logic.Function.Iterate
import Mathlib.Data.Nat.Factorization.Basic
import Definitions.hex_2d.hex_5f.Def_syracuseStep
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

theorem collatz_27_mod32_escaping_residual_after_three_inverse_runs (n T : ℕ)
    (hlarge : 1358954496 ≤ n) (hclass : n % 32 = 27)
    (hmod9 : n % 9 = 0 ∨ n % 9 = 1 ∨ n % 9 = 3 ∨ n % 9 = 6 ∨ n % 9 = 7)
    (hpreimage : ∀ t : ℕ, t ≤ 128 → n ≤ collatzMinPreimage 16 (collatzStep^[t] n))
    (h81 : n % 81 ≠ 10)
    (h9216 : n % 9216 ≠ 1563)
    (havoid : ∀ a m : ℕ, 3 * 2 ^ (a + m) ≤ 3 ^ m →
      ¬ 3 ^ m ∣ 2 ^ a * (3 * n + 1) + 1)
    (hescape : ∀ H : ℕ, ∃ u : ℕ, ∀ t : ℕ, u ≤ t → H < collatzStep^[t] n)
    (hfloor : ∀ t e q : ℕ, 0 < q → ¬ 2 ∣ q → ¬ 3 ∣ q →
      collatzStep^[t] n = 2^e*q → 1291845632 ≤ q)
    (hT : ∀ t : ℕ, T ≤ t → n^4 < collatzStep^[t] n)
    (hsearch : ¬ (∃ t : ℕ, t < T ∧ ∃ x e h q : ℕ → ℕ,
      x 0 = collatzStep^[t] n ∧ 0 < x 3 ∧ x 3 < n ∧
      (∀ i < 3, 0 < q i ∧ 2^(e i)*x i+1 = 3^(h i)*q i ∧
         x (i+1)+1 = 2^(h i)*q i) ∧
      (∀ i < 3, 2^(e i)*x i+1 < n^((3-i)+1))))
    (hcount : ∀ s L : ℕ, 0 < L →
      let y := syracuseStep^[s+1] n
      let E := ((Finset.range L).filter fun k =>
        3^k ≤ 2^((Finset.range k).sum fun i => (3*syracuseStep^[i] y+1).factorization 2)).card
      (n-1+E)^9*(n-6) ≤ y^9*(n-6+6*((L+1)/2))) :
    ∃ k a b : ℕ, 0 < k ∧ k < n ∧ collatzStep^[a] n = collatzStep^[b] k := by sorry
