-- Prove2me | Theorems.hex_9c.hex_7a.Thm_MFIrrev_Equilibrium_window_exp_sup
-- name    : MFIrrev.Equilibrium.window_exp_sup
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T14:42:10.707922+00:00
-- url     : https://prove2.me/theorems/9c7add87-0eaf-5525-91f6-d31725d55174
-- title:
--   $E[\sup_{u\le s\le u+1}e^{c(M_s-M_u)}]\le 5e^{c^2\bar\sigma^2}$
-- statement:
--   Work in the setting of Section 2, with $M_t=\int_0^t\sigma_{\varepsilon_s}dB_s$ and $\bar\sigma^2=\max\{\sigma_1^2,\sigma_2^2\}$. Let $c\in\mathbb R$ and let $0\le u\le u'\le u+1$ be a time window of length at most one. Then
--
--   $$E\Big[\sup_{u\le s\le u'}e^{\,c\,(M_s-M_u)}\Big]\le 5\,e^{c^2\bar\sigma^2}.$$
--
--   This is a local maximal inequality for the exponential of the stochastic integral $M$: on a unit time window, the running supremum of $e^{c(M_s-M_u)}$ has a mean bounded uniformly in the starting time $u$. It is the ingredient that replaces the Burkholder–Davis–Gundy step leading from (A.3) to the moment bound (A.4), and it is used again for the integrability of the investment cost in (2.5).
--
--   **Formalization Note** The expectation is the lower Lebesgue integral under $P$ of the $[0,\infty]$-valued supremum over the real interval $[u,u']$.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, Appendix A, proof of Proposition 4.1, passage from (A.3) to (A.4) (maximal estimate for the exponential martingale), p. 25

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem window_exp_sup (m : Params)
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (S : Setting Ω) (hS : IsSetting m P S)
    (c : ℝ) {u u' : ℝ≥0} (hu : u ≤ u') (hu1 : u' ≤ u + 1) :
    ∫⁻ ω, ⨆ s : Icc u u', ENNReal.ofReal (Real.exp (c * (S.M s ω - S.M u ω))) ∂P ≤
      ENNReal.ofReal (5 * Real.exp (c ^ 2 * max (m.σ 0 ^ 2) (m.σ 1 ^ 2))) := by
  sorry
end MFIrrev.Equilibrium
