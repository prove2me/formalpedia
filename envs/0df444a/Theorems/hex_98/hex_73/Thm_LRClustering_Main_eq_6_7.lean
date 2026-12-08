-- Prove2me | Theorems.hex_98.hex_73.Thm_LRClustering_Main_eq_6_7
-- name    : LRClustering.Main.eq_6_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T03:25:20.065823+00:00
-- url     : https://prove2.me/theorems/98731de2-c6cc-5471-9bef-09f6792e2c92
-- title:
--   Eqs. (6)-(7) — Lieb-Robinson bound $\|[\tau_t(A),B]\|\le2|Y|\|A\|\|B\|(e^{2|t|\|\Phi\|_\lambda}-1)e^{-\lambda d(x,Y)}$ for strictly local observables
-- statement:
--   In the setting of Theorem 1 (a finite metric space $V$, site dimensions at most $N$, an interaction $\Phi$, $\lambda>0$), let $x\in V$, let $Y\subseteq V$ be nonempty, and let $A\in\mathcal A_x$, $B\in\mathcal A_Y$. Then for every $t\in\mathbb R$,
--   $$\|[\tau_t(A),B]\|\le2|Y|\,\|A\|\|B\|\,e^{2|t|\|\Phi\|_\lambda-\lambda d(x,Y)}\qquad(6)$$
--   and, if $x\notin Y$,
--   $$\|[\tau_t(A),B]\|\le2|Y|\,\|A\|\|B\|\,\big(e^{2|t|\|\Phi\|_\lambda}-1\big)e^{-\lambda d(x,Y)}.\qquad(7)$$
--   Here $d(x,Y)=\min_{y\in Y}d(x,y)$, so $d(x,Y)=0$ in (6) when $x\in Y$.
--
--   Differences from the source:
--   - reading: Sec. 2 also allows an infinite vertex set (a net of finite systems, the quasi-local algebra $\mathcal A$, dynamics cited from [15]) → $V$ is an arbitrary finite metric space and $\mathcal A=\mathcal A_V$; reason: the paper defines $\tau_t$ only for finite $V$ (p. 2) and both proofs differentiate $e^{itH}Ae^{-itH}$ (Eq. (15)); the bounds do not depend on $|V|$
--   - encoding: $\Phi\in\mathcal B_\lambda$ ($\|\Phi\|_\lambda<\infty$) → any interaction $\Phi$ (no finiteness hypothesis); reason: for finite $V$ the supremum in (1) is a maximum of finitely many finite numbers (p. 2), so every interaction is in $\mathcal B_\lambda$
--   - encoding: a finite-dimensional Hilbert space $\mathcal H_x$ at each vertex with $\dim\mathcal H_x\le N$ → $\mathcal H_x=\mathbb C^{n(x)}$ with $n(x)\le N$, $N\in\mathbb N$; $\mathcal A_V$ = matrices over the product basis with the operator norm; reason: every finite-dimensional Hilbert space is unitarily equivalent to $\mathbb C^{\dim}$; commutators and operator norms are invariant
--   - reading: $\mathcal H_X=\bigotimes_{x\in V}\mathcal H_x$ (printed), $\mathcal A_X=\mathcal B(\mathcal H_X)\subset\mathcal A_V$ → $\mathcal A_X$ = operators $m\otimes 1_{V\setminus X}$ with $m$ acting on $\bigotimes_{x\in X}\mathcal H_x$ (`SupportedOn X`); reason: the printed index $V$ is a typo: $\mathcal H_X$ must depend on $X$, and the paper embeds $\mathcal A_X$ in $\mathcal A_V$ as $A\otimes 1$
--   - encoding: $Y\subset V$ with $d(x,Y)$ → `Y : Finset V` with `Y.Nonempty`; $d(x,Y)=\min_{y\in Y}d(x,y)$; reason: nondegeneracy: $d(x,\emptyset)$ is undefined; for $Y=\emptyset$ an element of $\mathcal A_\emptyset$ is a scalar
-- source:
--   Nachtergaele, Sims, Lieb-Robinson Bounds and the Exponential Clustering Theorem, arXiv:math-ph/0506030v3, Sec. 2, p. 3, Eqs. (6)-(7)

import Mathlib
import Definitions.hex_28.hex_9a.Def_LRClustering_Main_Setting

set_option autoImplicit false
open scoped Matrix.Norms.L2Operator

namespace LRClustering.Main

/-- Eqs. (6)-(7), arXiv:math-ph/0506030v3, Sec. 2, p. 3: the Lieb-Robinson bound for strictly
local observables. For `A ∈ A_x`, `B ∈ A_Y` (`Y` nonempty) and every `t ∈ ℝ`,
(6) `‖[τ_t(A), B]‖ ≤ 2|Y| ‖A‖ ‖B‖ e^{2|t|‖Φ‖_λ − λ d(x,Y)}`, and, if `x ∉ Y`,
(7) `‖[τ_t(A), B]‖ ≤ 2|Y| ‖A‖ ‖B‖ (e^{2|t|‖Φ‖_λ} − 1) e^{−λ d(x,Y)}`. -/
theorem eq_6_7 {V : Type*} [Fintype V] [DecidableEq V] [MetricSpace V]
    (n : V → ℕ) (N : ℕ) (hN : ∀ x, n x ≤ N)
    (Φ : Finset V → Obs n) (hΦ : IsInteraction Φ) (lam : ℝ) (hlam : 0 < lam)
    (x : V) (Y : Finset V) (hY : Y.Nonempty) (A B : Obs n)
    (hA : SupportedOn {x} A) (hB : SupportedOn Y B) (t : ℝ) :
    ‖comm (dyn Φ t A) B‖ ≤
        2 * (Y.card : ℝ) * ‖A‖ * ‖B‖ *
          Real.exp (2 * |t| * lamNorm N lam Φ - lam * setDist x Y) ∧
      (x ∉ Y →
        ‖comm (dyn Φ t A) B‖ ≤
          2 * (Y.card : ℝ) * ‖A‖ * ‖B‖ * (Real.exp (2 * |t| * lamNorm N lam Φ) - 1) *
            Real.exp (-(lam * setDist x Y))) := by sorry

end LRClustering.Main
