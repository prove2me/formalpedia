-- Prove2me | Theorems.hex_d2.hex_60.Thm_QuantumOnePCA369_PauliPCA_full_layer_threshold
-- name    : QuantumOnePCA369.PauliPCA.full_layer_threshold
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T09:40:56.781135+00:00
-- url     : https://prove2.me/theorems/d260c23a-8b54-5c33-9989-00f148fe7ca9
-- title:
--   Lemma 4.3: $2^{n-\ell}\le k\iff\ell\ge\ell_0=\lceil n-\log_2k\rceil$
-- statement:
--   Let $n\in\mathbb N$, $k\ge1$, and $\ell_0=\lceil n-\log_2k\rceil$ (the ceiling of a real number, truncated at $0$). Then:
--
--   1. for every layer $0\le\ell\le n$, $2^{n-\ell}\le k$ holds if and only if $\ell\ge\ell_0$;
--   2. $\ell_0\le n$;
--   3. if $k<2^n$, then $\ell_0\ge1$.
--
--   In Algorithm 4, the layers $\ell$ with $2^{n-\ell}\le k$ are those where the candidate subspace already has dimension at most $k$ and no pruning occurs ($U_s=\tilde U_s$, so $\tilde\Pi_s=\Pi_s$). Item 1 identifies these layers as exactly $\ell\ge\ell_0$, which is why the residuals vanish at layer $\ell_0$ (eq. (6)) and the error recursion in the proof of Lemma 4.3 only runs over $1\le\ell<\ell_0$. Item 3 is the condition $\ell_0\ge1$ assumed there.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), proof of Lemma 4.3 (p. 16): "For all $\ell$ such that $2^{n-\ell}\le k$, it holds that $\tilde\Pi_s=\Pi_s$. Also note that $r_x=0$ for all $x\in\{0,1\}^n$. Thus, if $\ell_0=\lceil n-\log_2(k)\rceil\ge1$, expanding (5) gives $\sum_{s\in\{0,1\}^{\ell_0}}r_s=0$. (6)"; Algorithm 4 (p. 15), line 7: "if $2^{n-\ell}\le k$ then Set $U_s=\tilde U_s$".

import Mathlib

namespace QuantumOnePCA369.PauliPCA

theorem full_layer_threshold :
    ∀ (n : ℕ) (k : ℝ), 1 ≤ k → (∀ ℓ : ℕ, ℓ ≤ n → ((2 : ℝ) ^ (n - ℓ) ≤ k ↔ ⌈(n : ℝ) - Real.logb 2 k⌉₊ ≤ ℓ)) ∧ ⌈(n : ℝ) - Real.logb 2 k⌉₊ ≤ n ∧ (k < 2 ^ n → 1 ≤ ⌈(n : ℝ) - Real.logb 2 k⌉₊) := by sorry

end QuantumOnePCA369.PauliPCA
