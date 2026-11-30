-- Prove2me | Theorems.hex_4a.hex_88.Thm_FullHolant_Supplement_lemma_F_6_26
-- name    : FullHolant.Supplement.lemma_F_6_26
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T07:21:32.140841+00:00
-- url     : https://prove2.me/theorems/4a888938-52d1-5f1f-a361-5d43fe97e959
-- title:
--   Lemma F.6.26 — rank-one diagonal restrictions
-- statement:
--   Let $r \ge 3$ and let $h : \mathbb{F}_2^r \to \mathbb{C}^\times$ be a nowhere-vanishing function with $h(0^r) = 1$. Suppose that for every pair of distinct indices $i \ne j$ the diagonal restriction $h|_{t_i = t_j}$, viewed as a function of the common bit $c = t_i = t_j$ and the other $r-2$ bits, has tensor rank one, i.e. there are functions $v_0, v_k : \{0,1\} \to \mathbb{C}$ with
--
--   $$h(t) = v_0(t_i)\prod_{k \ne i,j} v_k(t_k) \qquad \text{whenever } t_i = t_j.$$
--
--   Then:
--
--   1. If $r \ge 4$, there are $\rho_1,\dots,\rho_r \ne 0$ with $h(t) = \prod_{i=1}^r \rho_i^{t_i}$ for all $t$.
--   2. If $r = 3$, there are $\rho_1,\rho_2,\rho_3,\kappa \ne 0$ with
--   $$h(e_i) = \rho_i,\qquad h(e_i + e_j) = \kappa\rho_i\rho_j \ (i \ne j),\qquad h(111) = \kappa\rho_1\rho_2\rho_3.$$
--
--   This lemma recovers the logical coefficient tensor of a signature from its rank-one diagonal slices; it is the last step in bounding the minimum nonbinary arity by four in the odd-cyclic case (Theorem F.6.27).
--
--   **Formalization Note.** Indices are `Fin r`, bits are `Bool`; $e_i$ is `fun k => decide (k = i)`, $e_i + e_j$ is `fun k => decide (k = i ∨ k = j)` and $111$ is the all-true string. Rank one of the restriction is stated as an explicit factorization into one factor for the common bit and one factor for each of the other $r-2$ coordinates.
-- source:
--   Liu–Meng–Wang, A Full Complexity Dichotomy for Complex-Valued Boolean Holant Problems, arXiv:2610.00081, Lemma F.6.26, p.F-49 (PDF p.67), Eq. (F.29); cited there as [LM26a, Lemma 7.8].

import Mathlib

set_option autoImplicit false

namespace FullHolant.Supplement

/-- **Lemma F.6.26 (Rank-one diagonal restrictions).** -/
theorem lemma_F_6_26 (r : ℕ) (hr : 3 ≤ r) (h : (Fin r → Bool) → ℂ) (hnz : ∀ t, h t ≠ 0)
    (h0 : h (fun _ => false) = 1)
    (hrank : ∀ i j : Fin r, i ≠ j → ∃ (v₀ : Bool → ℂ) (v : Fin r → Bool → ℂ),
      ∀ t : Fin r → Bool, t i = t j →
        h t = v₀ (t i) * ∏ k ∈ (Finset.univ.erase i).erase j, v k (t k)) :
    (4 ≤ r → ∃ ρ : Fin r → ℂ, (∀ i, ρ i ≠ 0) ∧ ∀ t, h t = ∏ i, if t i then ρ i else 1) ∧
    (r = 3 → ∃ (ρ : Fin r → ℂ) (κ : ℂ), (∀ i, ρ i ≠ 0) ∧ κ ≠ 0 ∧
      (∀ i, h (fun k => decide (k = i)) = ρ i) ∧
      (∀ i j, i ≠ j → h (fun k => decide (k = i ∨ k = j)) = κ * ρ i * ρ j) ∧
      h (fun _ => true) = κ * ∏ i, ρ i) := by sorry

end FullHolant.Supplement
