-- Prove2me | Theorems.hex_d4.hex_f8.Thm_QuantumOnePCA369_PauliPCA_pruning_energy_explicit
-- name    : QuantumOnePCA369.PauliPCA.pruning_energy_explicit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T17:59:45.300273+00:00
-- url     : https://prove2.me/theorems/d4f8175f-837b-5a1a-b3fe-cf610f60db4f
-- title:
--   Lemma 4.2 with explicit constants $80$ and $160$
-- statement:
--   Let $\sigma=\lambda|v\rangle\langle v|+\nu$ with $\lambda>0$, a (possibly non-unit) vector $|v\rangle$ and $\nu\succeq0$. Let $\hat\sigma=\sigma+\xi$ with $\xi$ Hermitian, let $k\ge1$, and let $\Pi$ be the orthogonal projection onto a top-$k$ eigenspace of $\hat\sigma$ (any choice in case of degeneracy). Then for every $t\ge\operatorname{tr}(\nu)$,
--
--   $$\big\|(I-\Pi)|v\rangle\big\|_2^2\;\le\;\frac{80\,t}{\lambda k}+\frac{160\,k\,\|\xi\|_\infty^2}{\lambda\,(\lambda\langle v|v\rangle+t)} .$$
--
--   This is Lemma 4.2 (pruning energy bound) with the explicit absolute constants $80$ and $160$ that its proof produces. It is the per-layer estimate behind Algorithm 4: when the top-$k$ eigenspace of a noisy block estimate is kept, the fraction of the top eigenvector that is lost is at most the noise mass divided by $\lambda k$, plus a term quadratic in the estimation error.
--
--   **Formalization Note** `IsTopKProj` is the top-$k$ eigenprojection predicate and `opNorm` is the $\ell^2$ operator norm. The hypotheses $v\ne0$ and $k\le d$ of the milestone statement are not needed.
-- source:
--   Hansen–Li, Quantum 1-PCA with Pauli Measurements in Nearly Linear Time (STOC'27 #369), Lemma 4.2 (p. 13) and the end of its proof (p. 14): the two cases $t\ge\lambda\langle v|v\rangle/2$, giving $\frac{2t}{\lambda k}+\frac{4k\|\xi\|_\infty^2}{\lambda(\lambda\langle v|v\rangle+t)}$, and $t<\lambda\langle v|v\rangle/2$, giving $\frac{80\operatorname{tr}(\nu)}{\lambda k}+\frac{160k\|\xi\|_\infty^2}{\lambda(\lambda\langle v|v\rangle+t)}$

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic

open scoped ComplexOrder

namespace QuantumOnePCA369.PauliPCA

theorem pruning_energy_explicit :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℂ) (lam t : ℝ)
      (ν ξ Pj : Matrix ι ι ℂ) (k : ℕ),
      0 < lam → ν.PosSemidef → ξ.IsHermitian → 1 ≤ k →
      IsTopKProj ((lam : ℂ) • Matrix.vecMulVec v (star v) + ν + ξ) Pj k →
      (Matrix.trace ν).re ≤ t →
      normSq2 ((1 - Pj).mulVec v) ≤
        80 * t / (lam * k) + 160 * k * opNorm ξ ^ 2 / (lam * (lam * normSq2 v + t)) := by sorry

end QuantumOnePCA369.PauliPCA
