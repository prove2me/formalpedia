-- Prove2me | Theorems.hex_6e.hex_be.Thm_BvH16_proposition_2_1_bounded
-- name    : BvH16.proposition_2_1_bounded
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T00:58:58.863387+00:00
-- url     : https://prove2.me/theorems/6ebeae5c-1f33-54c7-8cf2-a5f06d8e4106
-- title:
--   Bandeira–van Handel comparison (Prop. 2.1 / Cor. 3.2) for bounded symmetric entries: $\mathbb E\operatorname{Tr}Z^{2p}\le\frac nr\mathbb E\operatorname{Tr}Y_r^{2p}$
-- statement:
--   Let $Z=(Z_{ij})$ be an $n\times n$ symmetric random matrix ($Z_{ij}=Z_{ji}$) on a probability space, such that
--
--   1. the entries $\{Z_{ij}: i\le j\}$ are independent;
--   2. each entry is symmetrically distributed, i.e. $Z_{ij}$ and $-Z_{ij}$ have the same law;
--   3. the entries are bounded, $|Z_{ij}|\le 1$ almost surely (so $\sigma_*\le1$ in the notation of the paper).
--
--   Let $\sigma^2=\max_i\sum_j\mathbb E[Z_{ij}^2]$, let $p\ge1$, and let $r$ be an integer with $r\ge\sigma^2+p$ (for instance $r=\lceil\sigma^2\rceil+p$). Let $Y_r$ be the $r\times r$ symmetric matrix with independent $N(0,1)$ entries on and above the diagonal. Then
--
--   $$
--   \mathbb E\operatorname{Tr}\big[Z^{2p}\big]\;\le\;\frac nr\,\mathbb E\operatorname{Tr}\big[Y_r^{2p}\big].
--   $$
--
--   This is the comparison principle of Bandeira and van Handel (Proposition 2.1), in the form that holds for symmetric bounded entries (Corollary 3.2 and Section 3.2: the proof only uses that odd moments vanish and that even moments are dominated by the variance times $\sigma_*^{2k-2}$). The proof expands $\operatorname{Tr}[Z^{2p}]$ over even closed walks, bounds the walks of a given shape by $n\sigma^{2(m-1)}$ (Lemma 2.5), and counts the walks of the same shape for $Y_r$ (Lemma 2.6), whose Gaussian moments are at least one.
--
--   **Formalization Note** The entries of $Y_r$ are parametrised by a standard Gaussian vector indexed by pairs $i\le j$, with $(Y_r)_{ij}=g_{\min(i,j),\max(i,j)}$. The symmetric-distribution hypothesis is stated as equality of the push-forward laws of $Z_{ij}$ and $-Z_{ij}$.
-- source:
--   A. S. Bandeira and R. van Handel, Sharp nonasymptotic bounds on the norm of random matrices with independent entries, Ann. Probab. 44(4) (2016) 2479-2506, https://arxiv.org/abs/1408.6185, Proposition 2.1 (p. 6), Lemmas 2.5-2.6 (pp. 9-10), Corollary 3.2 (p. 12) and Section 3.2

import Mathlib

open scoped Matrix
open MeasureTheory ProbabilityTheory

namespace BvH16

theorem proposition_2_1_bounded (n p r : ℕ) (hp : 1 ≤ p) {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Z : Fin n → Fin n → Ω → ℝ)
    (hmeas : ∀ i j, Measurable (Z i j)) (hsymm : ∀ i j ω, Z i j ω = Z j i ω)
    (hind : iIndepFun (fun q : {q : Fin n × Fin n // q.1 ≤ q.2} => Z q.1.1 q.1.2) P)
    (hsd : ∀ i j, P.map (Z i j) = P.map (fun ω => -Z i j ω))
    (hbd : ∀ i j, ∀ᵐ ω ∂P, |Z i j ω| ≤ 1)
    (hr : (⨆ i, ∑ j, ∫ ω, Z i j ω ^ 2 ∂P) + p ≤ r) :
    ∫ ω, ((Matrix.of fun i j => Z i j ω) ^ (2 * p)).trace ∂P ≤
      (n / r : ℝ) * ∫ g, ((Matrix.of fun i j : Fin r => g ⟨(min i j, max i j), min_le_max⟩) ^
          (2 * p)).trace ∂(Measure.pi fun _ : {q : Fin r × Fin r // q.1 ≤ q.2} => gaussianReal 0 1) := by
  sorry

end BvH16
