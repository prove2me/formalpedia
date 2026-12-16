-- Prove2me | Theorems.hex_da.hex_3f.Thm_GraphTensorCP_sum_perm_specWeight
-- name    : GraphTensorCP_sum_perm_specWeight
-- status  : Proved
-- author  : @OvermanOu
-- created : 2026-12-16T01:10:05.923429+00:00
-- url     : https://prove2.me/theorems/da3f31ea-0790-546f-9ac3-39eff9ac9a8d
-- title:
--   Symmetrized permutation sum of spectral edge weights
-- statement:
--   Let $K$ be a field, $n \ge 3$, and let $\varphi$ be a point in the Strassen asymptotic spectrum of order-$n$ tensors over $K$ with spectral edge weights $c_{i,j}(\varphi)$ and average edge weight $t(\varphi) = \frac{2}{n(n-1)}\sum_{1 \le i < j \le n} c_{i,j}(\varphi)$. For any two distinct indices $u \ne v$ in $\{1, \dots, n\}$, averaging over the symmetric group $S_n$ satisfies
--
--   $$\sum_{\pi \in S_n} c_{\pi(u), \pi(v)}(\varphi) = n!\, t(\varphi).$$
--
--   This double-counting identity turns any fixed pair of legs into the uniform edge-weight average when symmetrizing tensors over $S_n$.
--
--   **Formalization Note.** `Spec K n hn`, `specWeight`, and `tPhi` are defined in `Definitions.Def_GraphTensorCP_profile`.
-- source:
--   Huanyi Zhou, Asymptotic Rank of Weighted Graph Tensors via Completely Positive Bounds, https://arxiv.org/abs/2610.34273 (v3, 2026), Section 4.1, Proof of Lemma 4.2

import Mathlib
import Definitions.hex_46.hex_59.Def_GraphTensorCP_profile

universe u
open GraphTensorCP

theorem GraphTensorCP_sum_perm_specWeight {K : Type u} [Field K] {n : ℕ} (hn : 1 < n) (hn3 : 3 ≤ n)
    (φ : Spec K n hn) {u v : Fin n} (huv : u ≠ v) :
    ∑ π : Equiv.Perm (Fin n), specWeight φ (π u) (π v) =
      (n.factorial : ℝ) * tPhi φ := by sorry
