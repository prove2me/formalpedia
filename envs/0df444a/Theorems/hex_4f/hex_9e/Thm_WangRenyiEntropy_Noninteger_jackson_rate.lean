-- Prove2me | Theorems.hex_4f.hex_9e.Thm_WangRenyiEntropy_Noninteger_jackson_rate
-- name    : WangRenyiEntropy.Noninteger.jackson_rate
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T11:44:06.387234+00:00
-- url     : https://prove2.me/theorems/4f9ea2ff-5270-57ae-b670-7d41e01466a7
-- title:
--   Jackson-type rate $k^{-2\alpha}$ for polynomial approximation of $x^\alpha$ on $[0,1]$
-- statement:
--   For every real $\alpha>0$ there is a constant $C_\alpha>0$ such that for every degree $k\ge1$ some real polynomial $P_k$ of degree at most $k$ satisfies
--   $$\sup_{x\in[0,1]}\big|P_k(x)-x^{\alpha}\big|\le C_\alpha\,k^{-2\alpha}.$$
--
--   This is the upper bound $E_k(x^\alpha,[0,1])\le C_\alpha k^{-2\alpha}$ quoted in the proof of Lemma 2.2 from [Lub07, Theorem 8.1]. One proof: with $x=(1+\cos\theta)/2$ the function becomes $|\cos(\theta/2)|^{2\alpha}$, whose Fourier cosine coefficients decay like $j^{-2\alpha-1}$; truncating the expansion and using $\cos(j\theta)=T_j(2x-1)$ gives $P_k$.
-- source:
--   Qisheng Wang, Settling the Sample Complexity of Rényi Entropy Estimation, STOC 2027 submission #447, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/447.pdf, printed p. 6 (proof of Lemma 2.2, citing D. S. Lubinsky, Constr. Approx. 25 (2007), Theorem 8.1)

import Mathlib

namespace WangRenyiEntropy.Noninteger

theorem jackson_rate (α : ℝ) (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k → ∃ P : Polynomial ℝ, P.natDegree ≤ k ∧
      ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x - Real.rpow x α| ≤ C * Real.rpow k (-2 * α) := by sorry

end WangRenyiEntropy.Noninteger
