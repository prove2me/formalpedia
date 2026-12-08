-- Prove2me | Theorems.hex_79.hex_40.Thm_TrotterError_theorem_8
-- name    : TrotterError.theorem_8
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:02:47.574429+00:00
-- url     : https://prove2.me/theorems/794085db-c49b-543f-a022-685cae7a0fc7
-- title:
--   Theorem 8 — additive, exponentiated and multiplicative forms of the Trotter error of a general product formula, (32)-(34)
-- statement:
--   For every product formula $S(t)=\prod_{\upsilon=1}^{\Upsilon}\prod_{\gamma=1}^{\Gamma}e^{ta_{(\upsilon,\gamma)}H_{\pi_\upsilon(\gamma)}}$ (real coefficients, any permutations, any operators $H_\gamma$, $H=\sum_\gamma H_\gamma$): (1) $S(t)=e^{tH}+\int_0^td\tau\,e^{(t-\tau)H}S(\tau)T(\tau)$ for all $t\in\mathbb R$ with $T$ of (32); (2) $S(t)=\exp_{\mathcal T}(\int_0^td\tau\,(H+E(\tau)))$, i.e. $S(0)=I$ and $S'(\tau)=(H+E(\tau))S(\tau)$ for all $\tau$, with $E$ of (33); (3) $S(t)=e^{tH}(I+M(t))$ for all $t$ with $M(t)=\exp_{\mathcal T}(\int_0^td\tau\,e^{-\tau H}E(\tau)e^{\tau H})-I$ (34).
--
--   Differences from the source:
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
--   - encoding: time-ordered exponential exp_T(∫_0^t dτ G(τ)) → the evolution U with U(0) = I and U'(τ) = G(τ)U(τ) for all τ ∈ ℝ (`IsTimeOrderedEvolution`, `expT` = the chosen such U); reason: the paper's own definition (Section 2.2, p. 10); for continuous G the evolution exists and is unique
--   - encoding: products over pairs (υ',γ') ≺ (υ,γ) in the lexicographic order with the arrows of (6) → the pairs listed as k = Γυ + γ (`finProdFinEquiv`, lexicographic); →∏ over k' < k is the product of the first k factors in list order, ←∏ the reversed list; reason: same products; checked on S₁(t) = e^{tB}e^{tA} (Section 3.1)
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Theorem 8, p. 17

import Definitions.hex_17.hex_78.Def_TrotterError_ProductFormula

open scoped Matrix.Norms.L2Operator

namespace TrotterError

open ProductFormula

/-- **Theorem 8** (Types of Trotter error), arXiv:1912.08854v3, p. 17. For every product formula
`S(t) = ∏_{υ=1}^{Υ} ∏_{γ=1}^{Γ} e^{t a_(υ,γ) H_{π_υ(γ)}}` (15) and every `t ∈ ℝ`, with `H = Σ_γ H_γ`:
1. (additive form) `S(t) = e^{tH} + ∫_0^t dτ e^{(t−τ)H} S(τ) T(τ)` with `T` of (32);
2. (exponentiated form) `S(t) = exp_T(∫_0^t dτ (H + E(τ)))` with `E` of (33), i.e. `S(0) = I` and
   `S'(τ) = (H + E(τ)) S(τ)` for all `τ`;
3. (multiplicative form) `S(t) = e^{tH} (I + M(t))` with
   `M(t) = exp_T(∫_0^t dτ e^{−τH} E(τ) e^{τH}) − I` (34). -/
theorem theorem_8 {ι : Type} [Fintype ι] [DecidableEq ι] {Υ Γ : ℕ}
    (F : ProductFormula Υ Γ) (H : Fin Γ → Op ι) :
    (∀ t : ℝ, F.S H t = eT t (Hsum H) +
        ∫ τ in (0 : ℝ)..t, eT (t - τ) (Hsum H) * F.S H τ * F.T H τ) ∧
      IsTimeOrderedEvolution (fun τ => Hsum H + F.E H τ) (F.S H) ∧
      (∀ t : ℝ, F.S H t = eT t (Hsum H) * (1 + F.M H t)) := by sorry

end TrotterError
