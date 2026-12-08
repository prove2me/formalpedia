-- Prove2me | Theorems.hex_5c.hex_4d.Thm_MFIrrev_Equilibrium_exp_sup_bound
-- name    : MFIrrev.Equilibrium.exp_sup_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T16:20:31.863927+00:00
-- url     : https://prove2.me/theorems/5c4d9b58-e3f9-5b58-95c4-651ea086c3fa
-- title:
--   Maximal inequality $E\sup_{s\le T}e^{cM_s}\le 5e^{c^2\bar\sigma^2T}$
-- statement:
--   Let $M_t=\int_0^t\sigma_{\varepsilon_s}\,dB_s$ be the stochastic integral of the regime-switching model, with continuous paths and $M_0=0$, and put $\bar\sigma^2=\max(\sigma_1^2,\sigma_2^2)$. For every $c\in\mathbb R$ and every horizon $T\ge0$,
--
--   $$E\Big[\sup_{0\le s\le T}e^{cM_s}\Big]\ \le\ 5\,e^{c^2\bar\sigma^2T}.$$
--
--   This is a maximal inequality for exponentials of the martingale $M$. It shows that the running maximum of every exponential moment of $M$, and therefore of $Y_t$, $1/Y_t$ and of the reflected capacity, is integrable on each finite horizon. In the verification argument for the reflection policy it provides the integrable dominating functions needed to pass to the limit in Riemann–Stieltjes sums.
--
--   **Formalization Note** The supremum is taken in $[0,\infty]$ over $s\in[0,T]\subset\mathbb R_{\ge0}$, and the expectation is a lower Lebesgue integral.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1, pp. 26–27 (integrability of e^{-ρt}X^⋆_t-type running maxima used for dominated convergence); standard Doob-type maximal inequality for the exponential martingale exp(qM − q²/2⟨M⟩)

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem exp_sup_bound (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (c : ℝ) (T : ℝ≥0) :
    ∫⁻ ω, ⨆ s : Icc (0 : ℝ≥0) T, ENNReal.ofReal (Real.exp (c * S.M s ω)) ∂P ≤
      ENNReal.ofReal (5 * Real.exp (c ^ 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2) * T)) := by sorry
end MFIrrev.Equilibrium
