-- Prove2me | Theorems.hex_6c.hex_99.Thm_MuonLastIterate110_Stochastic_ae_summable_of_lintegral
-- name    : MuonLastIterate110.Stochastic.ae_summable_of_lintegral
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T05:16:19.432256+00:00
-- url     : https://prove2.me/theorems/6c99b02a-3f5e-5127-879d-4cd983d4419d
-- title:
--   Measurability of the Muon run and the Tonelli step of Theorem C.1
-- statement:
--   Let $F$ satisfy Assumption 3.1 and consider a finite-step Muon run satisfying the standing conditions ($J\ge1$, $\varepsilon\ge0$, $\eta_t>0$, $\beta_t\in[0,1)$, $\theta_t\in[0,1]$), driven by perturbations $\zeta_t(\omega)$ that are measurable functions on a measure space $(\Omega,\mu)$. Then the iterates $W_t$, momenta $M_t$, gradients $g_t=\nabla F(W_t)$ and input discrepancies $r_t=N_t-g_t$ are measurable functions of $\omega$ for every $t$. Moreover, if
--
--   $$\sum_{t\ge1}\eta_t\,\mathbb E\|r_t\|<\infty \qquad (C.5),$$
--
--   then $\mathbb E\sum_{t\ge1}\eta_t\|r_t\|<\infty$, and in particular $\sum_{t\ge1}\eta_t\|r_t\|<\infty$ almost surely (C.4).
--
--   This is the measurability and Tonelli step that turns the expected summability condition of Theorem C.1 into a pathwise one.
--
--   **Formalization Note** Expectations are lower Lebesgue integrals in $[0,\infty]$ of the extended norms; series are indexed from $t=1$.
-- source:
--   Ping Li and Vincent Y. F. Tan, Last-Iterate Stationarity of Muon with Finitely Many Newton-Schulz Iterations, STOC 2027 submission #110, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/110.pdf, Appendix C.2.3 (proof of Theorem C.1: '(C.5) and Tonelli's theorem imply (C.4) almost surely'), p. 23

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon

open MeasureTheory
open scoped ENNReal

namespace MuonLastIterate110.Stochastic

/-- Measurability of a Muon run driven by measurable perturbations, and the Tonelli step of
Theorem C.1: summable expected weighted discrepancies give almost-sure summability. -/
theorem ae_summable_of_lintegral {m n : ℕ} (S : Muon m n) (L Finf : ℝ)
    (hF : Assumption31 S.F L Finf) (hS : S.Admissible)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (ζ : ℕ → Ω → Mat m n)
    (hζ : ∀ t, Measurable (ζ t)) :
    (∀ t, Measurable (fun ω => S.W (fun s => ζ s ω) t)) ∧
    (∀ t, Measurable (fun ω => S.M (fun s => ζ s ω) t)) ∧
    (∀ t, Measurable (fun ω => S.g (fun s => ζ s ω) t)) ∧
    (∀ t, Measurable (fun ω => S.r (fun s => ζ s ω) t)) ∧
    ((∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) *
          ∫⁻ ω, ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ ∂μ) ≠ ∞ →
      (∫⁻ ω, ∑' t : ℕ, ENNReal.ofReal (S.η (t + 1)) * ‖S.r (fun s => ζ s ω) (t + 1)‖ₑ ∂μ) ≠ ∞ ∧
      ∀ᵐ ω ∂μ, Summable (fun t : ℕ => S.η (t + 1) * ‖S.r (fun s => ζ s ω) (t + 1)‖)) := by sorry

end MuonLastIterate110.Stochastic
