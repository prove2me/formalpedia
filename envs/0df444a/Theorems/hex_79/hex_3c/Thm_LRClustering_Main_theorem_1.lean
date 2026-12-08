-- Prove2me | Theorems.hex_79.hex_3c.Thm_LRClustering_Main_theorem_1
-- name    : LRClustering.Main.theorem_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T03:25:20.280715+00:00
-- url     : https://prove2.me/theorems/793c523d-2c71-5bdf-aa0e-9707d30f11be
-- title:
--   Theorem 1 — Lieb-Robinson bound $C_B(x,t)\le e^{2|t|\|\Phi\|_\lambda}C_B(x,0)+\sum_{y\neq x}e^{-\lambda d(x,y)}(e^{2|t|\|\Phi\|_\lambda}-1)C_B(y,0)$
-- statement:
--   Let $(V,d)$ be a finite metric space. Each vertex carries a finite-dimensional Hilbert space of dimension at most $N$. Let $\Phi$ be an interaction with dynamics $\tau_t(A)=e^{itH}Ae^{-itH}$, $H=\sum_X\Phi(X)$. Fix $\lambda>0$. Then for every $x\in V$, every $t\in\mathbb R$ and every $B\in\mathcal A_V$,
--   $$C_B(x,t)\le e^{2|t|\|\Phi\|_\lambda}C_B(x,0)+\sum_{y\in V,\ y\neq x}e^{-\lambda d(x,y)}\big(e^{2|t|\|\Phi\|_\lambda}-1\big)C_B(y,0),$$
--   where $C_B(x,t)=\sup_{0\neq A\in\mathcal A_x}\|[\tau_t(A),B]\|/\|A\|$ (Eq. (3)) and $\|\Phi\|_\lambda$ is the interaction norm of Eq. (1).
--
--   Differences from the source:
--   - reading: Sec. 2 also allows an infinite vertex set (a net of finite systems, the quasi-local algebra $\mathcal A$, dynamics cited from [15]) → $V$ is an arbitrary finite metric space and $\mathcal A=\mathcal A_V$; reason: the paper defines $\tau_t$ only for finite $V$ (p. 2) and both proofs differentiate $e^{itH}Ae^{-itH}$ (Eq. (15)); the bounds do not depend on $|V|$
--   - encoding: $\Phi\in\mathcal B_\lambda$ ($\|\Phi\|_\lambda<\infty$) → any interaction $\Phi$ (no finiteness hypothesis); reason: for finite $V$ the supremum in (1) is a maximum of finitely many finite numbers (p. 2), so every interaction is in $\mathcal B_\lambda$
--   - encoding: a finite-dimensional Hilbert space $\mathcal H_x$ at each vertex with $\dim\mathcal H_x\le N$ → $\mathcal H_x=\mathbb C^{n(x)}$ with $n(x)\le N$, $N\in\mathbb N$; $\mathcal A_V$ = matrices over the product basis with the operator norm; reason: every finite-dimensional Hilbert space is unitarily equivalent to $\mathbb C^{\dim}$; commutators and operator norms are invariant
--   - reading: $\mathcal H_X=\bigotimes_{x\in V}\mathcal H_x$ (printed), $\mathcal A_X=\mathcal B(\mathcal H_X)\subset\mathcal A_V$ → $\mathcal A_X$ = operators $m\otimes 1_{V\setminus X}$ with $m$ acting on $\bigotimes_{x\in X}\mathcal H_x$ (`SupportedOn X`); reason: the printed index $V$ is a typo: $\mathcal H_X$ must depend on $X$, and the paper embeds $\mathcal A_X$ in $\mathcal A_V$ as $A\otimes 1$
-- source:
--   Nachtergaele, Sims, Lieb-Robinson Bounds and the Exponential Clustering Theorem, arXiv:math-ph/0506030v3, Theorem 1, p. 3, Eq. (4)

import Mathlib
import Definitions.hex_28.hex_9a.Def_LRClustering_Main_Setting

set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace LRClustering.Main

/-- Theorem 1 (Lieb-Robinson Bound), arXiv:math-ph/0506030v3, p. 3, Eq. (4). On a finite metric
space `V` with site dimensions `n x ≤ N`, for every `λ > 0`, interaction `Φ`, vertex `x`, time
`t ∈ ℝ` and observable `B ∈ A_V`:
`C_B(x,t) ≤ e^{2|t|‖Φ‖_λ} C_B(x,0) + ∑_{y ≠ x} e^{−λ d(x,y)} (e^{2|t|‖Φ‖_λ} − 1) C_B(y,0)`. -/
theorem theorem_1 {V : Type*} [Fintype V] [DecidableEq V] [MetricSpace V]
    (n : V → ℕ) (N : ℕ) (hN : ∀ x, n x ≤ N)
    (Φ : Finset V → Obs n) (hΦ : IsInteraction Φ) (lam : ℝ) (hlam : 0 < lam)
    (x : V) (t : ℝ) (B : Obs n) :
    CB Φ B x t ≤
      Real.exp (2 * |t| * lamNorm N lam Φ) * CB Φ B x 0 +
        ∑ y ∈ Finset.univ.filter (fun y : V => y ≠ x),
          Real.exp (-(lam * dist x y)) * (Real.exp (2 * |t| * lamNorm N lam Φ) - 1) *
            CB Φ B y 0 := by sorry

end LRClustering.Main
