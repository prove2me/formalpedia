-- Prove2me | Theorems.hex_7d.hex_c2.Thm_LatticeTrotter_theorem_4
-- name    : LatticeTrotter.theorem_4
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:02:52.534903+00:00
-- url     : https://prove2.me/theorems/7dc21f45-23d9-5cb8-b093-e4654bbe0eac
-- title:
--   Theorem 4 (corrected: propagator $\mathscr E_{\mathcal T}(t)\mathscr E_{\mathcal T}(\tau)^\dagger$ in (94), $+$ sign in (95)): time-dependent local error representation
-- statement:
--   Let $H(t)=A(t)+B(t)$ with $A(t),B(t)$ Hermitian and infinitely differentiable, $\mathscr E_{\mathcal T}(t)=\exp_{\mathcal T}(-i\int_0^tdv\,H(v))$, and let $\mathscr S_{\mathcal T}(t)=\mathscr S_{\mathcal T,s}(t)\cdots\mathscr S_{\mathcal T,1}(t)$, $\mathscr S_{\mathcal T,k}(t)=e^{-itb_kB(t\beta_k)}e^{-ita_kA(t\alpha_k)}$, be a time-dependent $s$-stage canonical formula with real $a_k,b_k,\alpha_k,\beta_k$. Then
--   (94) $\mathscr S_{\mathcal T}(t)-\mathscr E_{\mathcal T}(t)=\int_0^t\mathscr E_{\mathcal T}(t)\mathscr E_{\mathcal T}(\tau)^\dagger\mathscr R_{\mathcal T}(\tau)d\tau$ for all real $t$, where $\mathscr R_{\mathcal T}(\tau)=\mathscr S_{\mathcal T}'(\tau)-[-iH(\tau)]\mathscr S_{\mathcal T}(\tau)$;
--   (94)-(96) $\mathscr R_{\mathcal T}(\tau)=\mathscr S_{\mathcal T}(\tau)\mathscr T_{\mathcal T}(\tau)$ for all $\tau$, with
--   $\mathscr T_{\mathcal T}(\tau)=\sum_{j=1}^s\big(P_{j-1}(\tau)^\dagger\mathscr I_{\mathcal T,R}(-i\tau a_jA(\tau\alpha_j),\tau)P_{j-1}(\tau)+P_j(\tau)^\dagger\mathscr I_{\mathcal T,L}(-i\tau b_jB(\tau\beta_j),\tau)P_j(\tau)\big)+P_s(\tau)^\dagger[iH(\tau)]P_s(\tau)$, $P_k=\mathscr S_{\mathcal T,k}\cdots\mathscr S_{\mathcal T,1}$, and $\mathscr I_{\mathcal T,L/R}$ of (96);
--   (97) if moreover $\mathscr S_{\mathcal T}$ has order $p\ge1$ ($\mathscr S_{\mathcal T}(t)=\mathscr E_{\mathcal T}(t)+O(t^{p+1})$), then $\mathscr T_{\mathcal T}(\tau)=p\int_0^1dx\,(1-x)^{p-1}\mathscr T_{\mathcal T}^{(p)}(x\tau)\frac{\tau^p}{p!}$ for all $\tau$.
--
--   Differences from the source:
--   - correction: (94): S_T(t) − E_T(t) = ∫_0^t E_T(t − τ) R_T(τ) dτ → ∫_0^t E_T(t) E_T(τ)† R_T(τ) dτ (the propagator from τ to t); reason: variation of constants for E' = −iH(t)E needs the propagator from τ to t, as the same section prints in (73), (82) and (86) (PDF 18-21: S_T(t) = E_T(t) + E_T(t)∫_0^t dτ₁ E_T†(τ₁)R_T(τ₁)); E_T(t − τ) is the evolution from 0 for time t − τ, and the printed (94) fails for genuinely time-dependent H (planner numerics, 4×4, t = 0.8: residual 0.24 printed vs 1e−5 corrected); for constant H the two agree; no excluded cases
--   - correction: (95): "− (∏_{l=j}^{1} S†_{T,l}(t)) I_{T,L}(−itb_jB(tβ_j), t)(∏_{l=1}^{j} S_{T,l}(t))", with t inside T_T(τ) → + P_j(τ)† I_{T,L}(G_j^B, τ) P_j(τ), with τ in place of the printed t throughout (95); reason: the derivation (90)-(91) on PDF 21 has + (d/dx e^{G_B}e^{G_A} = I_{T,L}e^{G_B}e^{G_A} + e^{G_B}e^{G_A}I_{T,R}); planner numerics at t = 0.6: ‖S_T†R_T − (95)‖ = 6.85 with −, 4e−6 with +; t for τ is notation; no excluded cases
--   - encoding: E_T(t) = exp_T(−i∫_0^t dv H(v)), the ideal evolution under H(t) → timeOrderedExp H t = V(t, 0) for a propagator V of H (published ExpProductFormula.IsPropagator: V(t₁,t₁) = I, ∂_{t₂}V(t₂,t₁) = −iH(t₂)V(t₂,t₁)), chosen by Classical.choice; 0 if none exists; reason: for continuous H the propagator exists and is unique (linear ODE with continuous coefficients), so timeOrderedExp H is the paper's E_T; the junk value never occurs for the smooth H of the theorem
--   - encoding: E_T(τ)^{−1} in the propagator; (97) "time-dependent pth-order formula" → E_T(τ)† (conjTranspose); order p as S_T − E_T =O[𝓝 0] |t|^{p+1} (TDFormula.HasOrderFor); reason: E_T(τ) is unitary for Hermitian H, so E_T(τ)^{−1} = E_T(τ)†, the form printed in (73), (82), (86); order as in Eq. (70)
--   - encoding: operators on a finite-dimensional Hilbert space; ‖·‖ the spectral norm → Matrix ι ι ℂ over a finite index type ι; ‖·‖ the ℓ² operator norm (scoped Matrix.Norms.L2Operator instances); derivatives and integrals in this normed space; reason: every operator of the paper is a finite matrix in a basis; the ℓ² operator norm is the spectral norm
-- source:
--   arXiv:1901.00564v2, Theorem 4, Supplementary Material p. S14 (PDF 21)

import Mathlib
import Definitions.hex_f4.hex_47.Def_LatticeTrotter_Basic
import Definitions.hex_df.hex_eb.Def_LatticeTrotter_TimeDependent

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ContDiff

noncomputable section

namespace LatticeTrotter

/-- Theorem 4 (time-dependent local error representation; arXiv:1901.00564v2, Supplementary
Material p. S14, PDF 21), **corrected: propagator `E_T(t)E_T(τ)†` in (94), `+` before the
`I_{T,L}` term of (95), `τ` for the printed `t` in (95)**. `H(t) = A(t) + B(t)` with `A`, `B`
infinitely differentiable and Hermitian-valued, `E_T(t) = exp_T(−i∫_0^t H)`, `S_T` a
time-dependent `s`-stage canonical formula (93):
(94) `S_T(t) − E_T(t) = ∫_0^t E_T(t)E_T(τ)† R_T(τ) dτ`, `R_T(τ) = S_T(τ) T_T(τ)` with `T_T` of
(95)-(96); (97) if `S_T` has order `p ≥ 1`, `T_T(τ) = p ∫_0^1 (1 − x)^{p−1} T_T^{(p)}(xτ) τ^p/p! dx`. -/
theorem theorem_4 {ι : Type} [Fintype ι] [DecidableEq ι] (A B : ℝ → Matrix ι ι ℂ)
    (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hAh : ∀ t : ℝ, (A t).IsHermitian) (hBh : ∀ t : ℝ, (B t).IsHermitian) (F : TDFormula) :
    (∀ t : ℝ, F.eval A B t - timeOrderedExp (A + B) t =
      ∫ τ in (0 : ℝ)..t,
        timeOrderedExp (A + B) t * (timeOrderedExp (A + B) τ)ᴴ * F.RT A B τ) ∧
    (∀ τ : ℝ, F.RT A B τ = F.eval A B τ * F.TT A B τ) ∧
    (∀ p : ℕ, 1 ≤ p → F.HasOrderFor A B p → ∀ τ : ℝ,
      F.TT A B τ = (p : ℝ) • ∫ x in (0 : ℝ)..1,
        ((1 - x) ^ (p - 1) * τ ^ p / (p.factorial : ℝ)) • iteratedDeriv p (F.TT A B) (x * τ)) := by sorry

end LatticeTrotter
