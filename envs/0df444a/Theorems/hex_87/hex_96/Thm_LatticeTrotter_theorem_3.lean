-- Prove2me | Theorems.hex_87.hex_96.Thm_LatticeTrotter_theorem_3
-- name    : LatticeTrotter.theorem_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:46.449824+00:00
-- url     : https://prove2.me/theorems/879648c7-02af-50e1-b15e-86b8acfd0d44
-- title:
--   Theorem 3: order conditions for time-dependent canonical product formulas (four equivalent conditions; $\mathscr R_{\mathcal T}$, $\mathscr T_{\mathcal T}$ unique)
-- statement:
--   Let $H(t)=A(t)+B(t)$ with $A(t),B(t)$ Hermitian and infinitely differentiable, $\mathscr E_{\mathcal T}(t)=\exp_{\mathcal T}(-i\int_0^tdv\,H(v))$, let $p\ge1$ be an integer and $\mathscr S_{\mathcal T}$ a time-dependent canonical product formula. The following are equivalent:
--   1. $\mathscr S_{\mathcal T}(t)=\mathscr E_{\mathcal T}(t)+O(t^{p+1})$;
--   2. $\mathscr S_{\mathcal T}^{(j)}(0)=\mathscr T_j(0)$ for all $0\le j\le p$, with $\mathscr T_j$ of (81);
--   3. there is an infinitely differentiable $\mathscr R_{\mathcal T}$ with $\mathscr R_{\mathcal T}^{(j)}(0)=0$ for $0\le j\le p-1$ such that $\mathscr S_{\mathcal T}(t)=\mathscr E_{\mathcal T}(t)+\mathscr E_{\mathcal T}(t)\int_0^td\tau_1\,\mathscr E_{\mathcal T}^\dagger(\tau_1)\mathscr R_{\mathcal T}(\tau_1)$ for all $t$ (82);
--   4. there is an infinitely differentiable $\mathscr T_{\mathcal T}$ with $\mathscr T_{\mathcal T}^{(j)}(0)=0$ for $0\le j\le p-1$ such that the same holds with $\mathscr S_{\mathcal T}(\tau_1)\mathscr T_{\mathcal T}(\tau_1)$ in place of $\mathscr R_{\mathcal T}(\tau_1)$.
--
--   Furthermore $\mathscr R_{\mathcal T}(t)=\mathscr S_{\mathcal T}'(t)-[-iH(t)]\mathscr S_{\mathcal T}(t)$ and $\mathscr T_{\mathcal T}(t)=\mathscr S_{\mathcal T}^\dagger(t)\mathscr R_{\mathcal T}(t)$ are uniquely determined: any continuous function satisfying the identity of 3 (resp. 4) for all $t$ equals them.
--
--   Differences from the source:
--   - encoding: E_T(t) = exp_T(−i∫_0^t dv H(v)), the ideal evolution under H(t) → timeOrderedExp H t = V(t, 0) for a propagator V of H (published ExpProductFormula.IsPropagator: V(t₁,t₁) = I, ∂_{t₂}V(t₂,t₁) = −iH(t₂)V(t₂,t₁)), chosen by Classical.choice; 0 if none exists; reason: for continuous H the propagator exists and is unique (linear ODE with continuous coefficients), so timeOrderedExp H is the paper's E_T; the junk value never occurs for the smooth H of the theorem
--   - generalization: R and T are uniquely determined (in the setting of conditions 3-4, infinitely differentiable functions) → every continuous R (resp. T) satisfying the integral identity for all t equals S' − (−iH)S (resp. S†(S' − (−iH)S)); reason: uniqueness among continuous functions implies uniqueness among infinitely differentiable ones
--   - encoding: F(t) = O(t^{p+1}) (as t → 0) → F =O[𝓝 0] (t ↦ |t|^{p+1}) (Asymptotics.IsBigO); reason: the order conditions are local at t = 0; |t|^{p+1} and t^{p+1} have the same norm
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Theorem 3, Supplementary Material p. S12 (PDF 19)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_df.hex_eb.Def_LatticeTrotter_TimeDependent

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Theorem 3 (order conditions for time-dependent canonical product formulas;
arXiv:1901.00564v2, Supplementary Material p. S12, PDF 19). `H(t) = A(t) + B(t)` with `A`, `B`
infinitely differentiable and Hermitian-valued, `E_T(t) = exp_T(−i∫_0^t H)`, `S_T` a
time-dependent canonical formula and `p ≥ 1`. Equivalent:
(1) `S_T(t) = E_T(t) + O(t^{p+1})`; (2) `S_T^{(j)}(0) = T_j(0)` for `0 ≤ j ≤ p` (Eq. (81));
(3) `S_T(t) = E_T(t) + E_T(t)∫_0^t E_T(τ₁)† R_T(τ₁) dτ₁` (Eq. (82)) for some `C^∞` `R_T` with
`R_T^{(j)}(0) = 0`, `0 ≤ j ≤ p − 1`; (4) the same with `S_T(τ₁)T_T(τ₁)` in place of `R_T(τ₁)`.
Moreover `R_T = S_T' − [−iH]S_T` and `T_T = S_T†R_T` are uniquely determined. -/
theorem theorem_3 {ι : Type} [Fintype ι] [DecidableEq ι] (A B : ℝ → Matrix ι ι ℂ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAh : ∀ t : ℝ, (A t).IsHermitian) (hBh : ∀ t : ℝ, (B t).IsHermitian)
    (F : TDFormula) (p : ℕ) (hp : 1 ≤ p) :
    List.TFAE
      [F.HasOrderFor A B p,
       ∀ j : ℕ, j ≤ p → iteratedDeriv j (F.eval A B) 0 = Tj (A + B) j 0,
       ∃ R : ℝ → Matrix ι ι ℂ, ContDiff ℝ ∞ R ∧
         (∀ j : ℕ, j ≤ p - 1 → iteratedDeriv j R 0 = 0) ∧
         ∀ t : ℝ, F.eval A B t = timeOrderedExp (A + B) t +
           timeOrderedExp (A + B) t * ∫ τ in (0 : ℝ)..t, (timeOrderedExp (A + B) τ)ᴴ * R τ,
       ∃ T : ℝ → Matrix ι ι ℂ, ContDiff ℝ ∞ T ∧
         (∀ j : ℕ, j ≤ p - 1 → iteratedDeriv j T 0 = 0) ∧
         ∀ t : ℝ, F.eval A B t = timeOrderedExp (A + B) t +
           timeOrderedExp (A + B) t *
             ∫ τ in (0 : ℝ)..t, (timeOrderedExp (A + B) τ)ᴴ * (F.eval A B τ * T τ)] ∧
    (∀ R : ℝ → Matrix ι ι ℂ, Continuous R →
      (∀ t : ℝ, F.eval A B t = timeOrderedExp (A + B) t +
        timeOrderedExp (A + B) t * ∫ τ in (0 : ℝ)..t, (timeOrderedExp (A + B) τ)ᴴ * R τ) →
      ∀ t : ℝ, R t = F.RT A B t) ∧
    (∀ T : ℝ → Matrix ι ι ℂ, Continuous T →
      (∀ t : ℝ, F.eval A B t = timeOrderedExp (A + B) t +
        timeOrderedExp (A + B) t *
          ∫ τ in (0 : ℝ)..t, (timeOrderedExp (A + B) τ)ᴴ * (F.eval A B τ * T τ)) →
      ∀ t : ℝ, T t = (F.eval A B t)ᴴ * F.RT A B t) := by sorry

end LatticeTrotter
