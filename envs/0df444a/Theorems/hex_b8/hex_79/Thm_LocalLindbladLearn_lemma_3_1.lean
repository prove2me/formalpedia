-- Prove2me | Theorems.hex_b8.hex_79.Thm_LocalLindbladLearn_lemma_3_1
-- name    : LocalLindbladLearn.lemma_3_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:13:59.892702+00:00
-- url     : https://prove2.me/theorems/b8798058-9bdb-570b-81d8-07a57b8bef7a
-- title:
--   Local derivative bound $|R^{(r)}_{vw}(t)|\le r!(k\lambda_{\mathrm{loc}})^r$
-- statement:
--   Let $\mathcal L$ be a $k$-local Lindbladian on $n$ qubits (Hamiltonian coefficients $h_a\in\mathbb R$, Kossakowski matrix $\gamma=(\gamma_{bc})_{b,c\neq0}$ Hermitian positive semidefinite), and let $\lambda\ge\lambda_{\mathrm{loc}}$, where $\lambda_{\mathrm{loc}}=\max_i\sum_{S\ni i}\|\mathcal L_S^\dagger\|_{\infty\to\infty}$ is the local dynamical strength. For every $(v,w)\in\mathcal T_k$, every $r\in\mathbb N$ and every $t\ge0$, the PTM entry $R_{vw}(t)=2^{-n}\operatorname{tr}(P_ve^{t\mathcal L}(P_w))$ satisfies
--   $$\big|R^{(r)}_{vw}(t)\big|\le r!\,(k\lambda)^r .$$
--
--   The bound controls the remainder of the Chebyshev interpolation used to estimate $L_{vw}=R'_{vw}(0)$ (Lemma 3.2).
--
--   Differences from the source:
--   - encoding: the local dynamical strength $\lambda_{\mathrm{loc}}$ in the bound → any $\lambda$ with $\lambda_{\mathrm{loc}}\le\lambda$ (`LocalStrengthLE c lam`), bound $r!(k\lambda)^r$; reason: for $n\ge1$, $\lambda_{\mathrm{loc}}\ge0$ and the bound is nondecreasing in $\lambda\ge0$, so the statement at $\lambda=\lambda_{\mathrm{loc}}$ is the paper's and implies the others
--   - encoding: an $n$-qubit, $k$-local Lindbladian (with $n,k\ge1$ implicit) → hypotheses `1 ≤ n`, `1 ≤ k`; reason: nondegeneracy: excludes only the empty system and the Lindbladian with no terms
--   - encoding: PTM entries $R_{vw}(t)$, $L_{vw}$ (real) → real parts of $2^{-n}\operatorname{tr}(\cdot)$; reason: the traces are real for a Lindbladian; same values
--   - encoding: $r$-th derivative of $t\mapsto R_{vw}(t)$ at $t\ge0$ → `iteratedDeriv r` of the entire function $t\mapsto R_{vw}(t)$ on $\mathbb R$, evaluated at $t\ge0$; reason: the function is smooth on $\mathbb R$; the one-sided and two-sided derivatives agree
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Lemma 3.1, p. 18 (PDF 20)

import Mathlib
import Definitions.hex_dc.hex_ef.Def_LocalLindbladLearn_PTM
import Definitions.hex_8d.hex_70.Def_ArbLindbladLearn_IsLindbladCoeffs
import Definitions.hex_6d.hex_8b.Def_ArbLindbladLearn_Supplement_IsKLocal
import Definitions.hex_53.hex_d9.Def_ArbLindbladLearn_Supplement_LocalStrengthLE

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal
open LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

namespace LocalLindbladLearn

/-- Lemma 3.1 (p. 18, PDF 20), arXiv:2606.20535v3: for a `k`-local Lindbladian with local
dynamical strength `λ_loc ≤ lam`, every derivative of a target PTM entry obeys
`|R_vw^{(r)}(t)| ≤ r! (k lam)^r` for `(v, w) ∈ 𝒯_k`, `r ∈ ℕ`, `t ≥ 0`. -/
theorem lemma_3_1 {n : ℕ} (hn : 1 ≤ n) (k : ℕ) (hk : 1 ≤ k) (c : Coeffs n)
    (hc : IsLindbladCoeffs c) (hloc : IsKLocal k c) (lam : ℝ) (hlam : LocalStrengthLE c lam)
    (v w : Pauli n) (hvw : (v, w) ∈ Tk n k) (r : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    |iteratedDeriv r (fun s : ℝ => ptmR c s v w) t| ≤ (r.factorial : ℝ) * ((k : ℝ) * lam) ^ r := by sorry

end LocalLindbladLearn
