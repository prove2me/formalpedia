-- Prove2me | Theorems.hex_b2.hex_6f.Thm_GirthBethe_Sharp_ar_ordered_phi_bound
-- name    : GirthBethe.Sharp.ar_ordered_phi_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:13:26.600853+00:00
-- url     : https://prove2.me/theorems/b26f840a-ffa3-5cbe-bfd6-157e1539ff5c
-- title:
--   Anari–Rezaei Lemma 12: $\varphi(p)\le\log 2$ on $\Delta_n$
-- statement:
--   For every $n$ and every probability vector $p=(p_1,\dots,p_n)\in\Delta_n$,
--
--   $$\varphi(p)=\sum_{k=1}^n p_k\log(p_1+\dots+p_k)+\sum_{k=1}^n p_k\log(p_k+\dots+p_n)-2\sum_{k=1}^n(1-p_k)\log(1-p_k)\le\log 2.$$
--
--   Pairing each ordering with its reverse, the Anari–Rezaei functional satisfies $F(q)=\tfrac12\,\mathbb E_\pi\,\varphi(q_{\pi(1)},\dots,q_{\pi(n)})$, so this lemma gives Proposition 2.10, $F\le(\log 2)/2$. Equality holds at $(1/2,1/2)$.
--
--   **Formalization Note** Coordinates are indexed by `Fin n`; prefix and suffix sums are over `Iic k` and `Ici k`, and Lean's $\log 0=0$ gives $0\log0=0$.
-- source:
--   Anari–Rezaei, A tight analysis of Bethe approximation for permanent, arXiv:1811.02933v2, p. 13, Lemma 12 (used in the proof of Lemma 10)

import Mathlib

open Finset
namespace GirthBethe.Sharp

/-- Anari–Rezaei, Lemma 12 (arXiv:1811.02933v2, p. 13): for every `p ∈ Δ_n`,
`φ(p) = ∑_k p_k log(p_1 + ⋯ + p_k) + ∑_k p_k log(p_k + ⋯ + p_n) - 2 ∑_k (1 - p_k) log(1 - p_k) ≤ log 2`. -/
theorem ar_ordered_phi_bound (n : ℕ) (p : Fin n → ℝ) (hp : p ∈ stdSimplex ℝ (Fin n)) :
    (∑ k, p k * Real.log (∑ j ∈ Iic k, p j)) + (∑ k, p k * Real.log (∑ j ∈ Ici k, p j)) -
        2 * ∑ k, (1 - p k) * Real.log (1 - p k) ≤ Real.log 2 := by sorry

end GirthBethe.Sharp
