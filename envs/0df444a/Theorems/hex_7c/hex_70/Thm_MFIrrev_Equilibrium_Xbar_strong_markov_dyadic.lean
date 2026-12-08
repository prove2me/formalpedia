-- Prove2me | Theorems.hex_7c.hex_70.Thm_MFIrrev_Equilibrium_Xbar_strong_markov_dyadic
-- name    : MFIrrev.Equilibrium.Xbar_strong_markov_dyadic
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:48:17.816836+00:00
-- url     : https://prove2.me/theorems/7c70a32b-db6b-5341-938b-61eb015d39f0
-- title:
--   Strong Markov property of $(\bar X,\varepsilon)$ at dyadic-valued stopping times
-- statement:
--   Work in the regime-switching setting of Section 2, with filtration $\mathbb F=(\mathcal F_t)_{t\ge0}$. For an initial capacity $x$ let $\bar X^x$ be the process (4.14), $\bar X^x_t=x\exp\big(-\delta t+\tfrac12\int_0^t\sigma^2_{\varepsilon_u}du+\int_0^t\sigma_{\varepsilon_u}dB_u\big)$, and for $j\in\{1,2\}$ let $P_j=P(\,\cdot\mid\varepsilon_0=j)$.
--
--   Let $\tau$ be an $\mathbb F$-stopping time with values in the dyadic grid $2^{-p}\mathbb N\cup\{\infty\}$ for some fixed $p\in\mathbb N$, let $Z$ be an $\mathcal F_\tau$-measurable random element with values in a measurable space $\Gamma$, and let $\Phi:\Gamma\times\mathbb R^{[0,\infty)}\times\{1,2\}^{[0,\infty)}\to[0,\infty]$ be measurable. Then
--
--   $$\mathbb E\Big[\mathbf 1_{\{\tau<\infty\}}\,\Phi\big(Z,(\bar X^x_{\tau+r})_{r\ge0},(\varepsilon_{\tau+r})_{r\ge0}\big)\Big]=\sum_{j=1}^2\mathbb E\Big[\mathbf 1_{\{\tau<\infty,\ \varepsilon_\tau=j\}}\,\Psi_j\big(Z,\bar X^x_\tau\big)\Big],$$
--
--   where $\Psi_j(z,y)=\mathbb E_{P_j}\big[\Phi\big(z,(\bar X^y_r)_{r\ge0},(\varepsilon_r)_{r\ge0}\big)\big]$.
--
--   This is the strong Markov property of $(\bar X,\varepsilon)$ at stopping times taking countably many (dyadic) values: given $\mathcal F_\tau$ on $\{\tau<\infty\}$, the future of the pair is distributed as $(\bar X^y,\varepsilon)$ under $P_j$, started from the current state $y=\bar X^x_\tau$ and regime $j=\varepsilon_\tau$. Dyadic stopping times approximate general stopping times from above, so this is the first step towards the strong Markov arguments used in the proof of Proposition 4.2.
--
--   **Formalization Note** $\mathcal F_\tau$ is Mathlib's `hτ.measurableSpace`; on $\{\tau<\infty\}$ the value of $\tau$ is read through `WithTop.untopD 0`. Regime index `0` is the paper's regime 1.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.14) and Appendix A, proof of Proposition 4.2 ('standard arguments based on strong Markov property')

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_strong_markov_dyadic (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (p : ℕ) (x : ℝ)
    (τ : Ω → WithTop ℝ≥0) (hτ : IsStoppingTime S.ℱ τ)
    (hτd : ∀ ω (s : ℝ≥0), τ ω = s → ∃ k : ℕ, s = (k : ℝ≥0) / 2 ^ p)
    {γ : Type} [MeasurableSpace γ] (Z : Ω → γ) (hZ : Measurable[hτ.measurableSpace] Z)
    (Φ : γ → (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ≥0∞)
    (hΦ : Measurable fun q : γ × ((ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2)) => Φ q.1 q.2.1 q.2.2) :
    ∫⁻ ω in {ω | τ ω ≠ ⊤}, Φ (Z ω) (fun r => Xbar m S x ((τ ω).untopD 0 + r) ω)
        (fun r => S.ε ((τ ω).untopD 0 + r) ω) ∂P =
      ∑ j : Fin 2, ∫⁻ ω in {ω | τ ω ≠ ⊤ ∧ S.ε ((τ ω).untopD 0) ω = j},
        ∫⁻ ω', Φ (Z ω) (fun r => Xbar m S (Xbar m S x ((τ ω).untopD 0) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) ∂P := by sorry
end MFIrrev.Equilibrium
