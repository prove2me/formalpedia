-- Prove2me | Theorems.hex_79.hex_f1.Thm_OptDQI_theorem_IV_4
-- name    : OptDQI.theorem_IV_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:21.747779+00:00
-- url     : https://prove2.me/theorems/79f10120-d273-50fa-9854-b935f034ab5d
-- title:
--   Theorem IV.4 — affine intersections of the Maiorana–McFarland set $S_k$
-- statement:
--   For every positive integer $k$ and every affine subspace $A\subseteq\mathbb F_2^{2k}$ of dimension $d=\dim A$,
--
--   $$
--   |A\cap S_k|\le\begin{cases}2^d&d<k\\ 2^{d-1}+2^{k-2}&k\le d<2k-1\\ 2^{2k-2}&d=2k-1\\ 2^{2k-1}-2^{k-1}&d=2k\end{cases}
--   $$
--
--   where $S_k=\{(x_1,\dots,x_{2k})\in\mathbb F_2^{2k}:\sum_{i=1}^kx_ix_{i+k}=1 \bmod 2\}$.
--
--   Dividing by $|A|=2^d$ bounds the best fraction of $S_k$ that an affine subspace of codimension $s=2k-d$ can capture; this is the overlap table (A9) that limits Extended Prange's algorithm.
--
--   **Formalization Note** The four cases are stated as four implications.
--
--   Differences from the source:
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
--   - encoding: a $d$-dimensional affine subspace $A$ of $\mathbb F_2^{2k}$ → a Mathlib `AffineSubspace` that is nonempty, with $\dim A$ the `finrank` of its direction; reason: Mathlib's affine subspaces include the empty one, which the paper's do not; nonemptiness is required, so the instances are the same
--   - encoding: bounds with exponents such as $2^{k-3}$, $2^{\dim B-1}$ → real-valued bounds with integer exponents (`zpow`); reason: natural-number subtraction would truncate $2^{k-3}$ at $k=2$ to $1$ instead of $1/2$; same values as the paper
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 27, Theorem IV.4, eqs. (97)-(98)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- Theorem IV.4 (arXiv:2510.10967v2, p. 27, eq. (97)). For every positive integer $k$ and every nonempty
affine subspace $A \subseteq \mathbb F_2^{2k}$ of dimension $d$:
$|A \cap S_k| \le 2^d$ if $d < k$; $\le 2^{d-1} + 2^{k-2}$ if $k \le d < 2k - 1$; $\le 2^{2k-2}$ if
$d = 2k - 1$; $\le 2^{2k-1} - 2^{k-1}$ if $d = 2k$. -/
theorem theorem_IV_4 (k d : ℕ) (hk : 1 ≤ k) (A : AffineSubspace (ZMod 2) (V k))
    (hA : (A : Set (V k)).Nonempty) (hdim : Module.finrank (ZMod 2) A.direction = d) :
    (d < k → (((A : Set (V k)) ∩ Sset k).ncard : ℝ) ≤ (2 : ℝ) ^ d) ∧
    (k ≤ d → d + 1 < 2 * k →
      (((A : Set (V k)) ∩ Sset k).ncard : ℝ) ≤ (2 : ℝ) ^ ((d : ℤ) - 1) + (2 : ℝ) ^ ((k : ℤ) - 2)) ∧
    (d + 1 = 2 * k → (((A : Set (V k)) ∩ Sset k).ncard : ℝ) ≤ (2 : ℝ) ^ ((2 * k : ℤ) - 2)) ∧
    (d = 2 * k → (((A : Set (V k)) ∩ Sset k).ncard : ℝ) ≤
      (2 : ℝ) ^ ((2 * k : ℤ) - 1) - (2 : ℝ) ^ ((k : ℤ) - 1)) := by sorry

end OptDQI
