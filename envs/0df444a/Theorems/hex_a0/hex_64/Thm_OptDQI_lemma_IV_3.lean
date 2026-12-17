-- Prove2me | Theorems.hex_a0.hex_64.Thm_OptDQI_lemma_IV_3
-- name    : OptDQI.lemma_IV_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:28:19.904557+00:00
-- url     : https://prove2.me/theorems/a0645306-6a3f-590b-a6c4-27a87992394d
-- title:
--   Lemma IV.3 — bounds for $k\le\dim A<2k-1$
-- statement:
--   Let $k,d$ be positive integers and $A\subseteq\mathbb F_2^{2k}$ a $d$-dimensional affine subspace. If $k\le d<2k-1$, then
--
--   $$
--   |A\cap R_k|\le 2^{d-1}+2^{k-1},\qquad |A\cap S_k|\le 2^{d-1}+2^{k-2}.
--   $$
--
--   This is the central case of Theorem IV.4: in these dimensions the intersection with $S_k$ exceeds half of $A$ by at most $2^{k-2}$.
--
--   Differences from the source:
--   - encoding: $\mathbb F_2^{2k}$ with coordinates $x_1,\dots,x_{2k}$ and $S_k$ via $\sum_i x_ix_{i+k}$ → pairs $(x,y)\in\mathbb F_2^k\times\mathbb F_2^k$ with $y_i=x_{i+k}$, $R_k,S_k$ as in (10)-(11); reason: the paper's own equivalent form (10)-(11) of the same sets; same instances
--   - encoding: a $d$-dimensional affine subspace $A$ of $\mathbb F_2^{2k}$ → a Mathlib `AffineSubspace` that is nonempty, with $\dim A$ the `finrank` of its direction; reason: Mathlib's affine subspaces include the empty one, which the paper's do not; nonemptiness is required, so the instances are the same
--   - encoding: bounds with exponents such as $2^{k-3}$, $2^{\dim B-1}$ → real-valued bounds with integer exponents (`zpow`); reason: natural-number subtraction would truncate $2^{k-3}$ at $k=2$ to $1$ instead of $1/2$; same values as the paper
--   - encoding: $d<2k-1$ → `d + 1 < 2 * k`; reason: avoids natural-number subtraction; same condition
-- source:
--   Khattar, Shutty, Gidney, Zalcman, Yosri, Maslov, Babbush, Jordan, Verifiable Quantum Advantage via Optimized DQI Circuits, arXiv:2510.10967v2, p. 25, Lemma IV.3, eqs. (57)-(58)

import Mathlib
import Definitions.hex_7a.hex_64.Def_OptDQI_Bent

namespace OptDQI

/-- Lemma IV.3 (arXiv:2510.10967v2, p. 25). Let $k, d$ be positive integers and $A \subseteq
\mathbb F_2^{2k}$ a nonempty $d$-dimensional affine subspace. If $k \le d < 2k - 1$, then
$|A \cap R_k| \le 2^{d-1} + 2^{k-1}$ (57) and $|A \cap S_k| \le 2^{d-1} + 2^{k-2}$ (58). -/
theorem lemma_IV_3 (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d) (A : AffineSubspace (ZMod 2) (V k))
    (hA : (A : Set (V k)).Nonempty) (hdim : Module.finrank (ZMod 2) A.direction = d)
    (hkd : k ≤ d) (hd2 : d + 1 < 2 * k) :
    ((((A : Set (V k)) ∩ Rset k).ncard : ℝ) ≤ (2 : ℝ) ^ ((d : ℤ) - 1) + (2 : ℝ) ^ ((k : ℤ) - 1)) ∧
      ((((A : Set (V k)) ∩ Sset k).ncard : ℝ) ≤ (2 : ℝ) ^ ((d : ℤ) - 1) + (2 : ℝ) ^ ((k : ℤ) - 2)) := by sorry

end OptDQI
