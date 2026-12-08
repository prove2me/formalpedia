-- Prove2me | Theorems.hex_5e.hex_10.Thm_MFIrrev_Equilibrium_Xbar_markov_set
-- name    : MFIrrev.Equilibrium.Xbar_markov_set
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T20:15:53.765459+00:00
-- url     : https://prove2.me/theorems/5e1006ea-ce50-521d-b419-c66a69abd01b
-- title:
--   Markov property of $(\bar X,\varepsilon)$ at dyadic times on $\mathcal F_s$-events (integrable form)
-- statement:
--   Work in the regime-switching setting of Section 2. For an initial capacity $x$ let $\bar X^x$ be the process (4.14), and for $j\in\{1,2\}$ let $P_j=P(\,\cdot\mid\varepsilon_0=j)$.
--
--   Fix a dyadic time $s=a/2^p$ and an event $A\in\mathcal F_s$. Let $\Phi:\mathbb R^{[0,\infty)}\times\{1,2\}^{[0,\infty)}\to\mathbb R$ be measurable for the product $\sigma$-algebras, and assume $\mathbf 1_A\,\Phi\big((\bar X^x_{s+r})_{r\ge0},(\varepsilon_{s+r})_{r\ge0}\big)$ is integrable. Put $\Psi_j(y)=\mathbb E_{P_j}\big[\Phi\big((\bar X^y_r)_{r\ge0},(\varepsilon_r)_{r\ge0}\big)\big]$. Then:
--
--   1. for each $j$, the function $\omega\mapsto\Psi_j(\bar X^x_s(\omega))$ is integrable on $A\cap\{\varepsilon_s=j\}$;
--   2. the Markov identity holds:
--
--   $$\int_A\Phi\big(\bar X^x_{s+\cdot},\varepsilon_{s+\cdot}\big)\,dP=\sum_{j=1}^2\int_{A\cap\{\varepsilon_s=j\}}\Psi_j\big(\bar X^x_s\big)\,dP.$$
--
--   This is the real-valued (signed, integrable) form of the Markov property of $(\bar X,\varepsilon)$ at dyadic times, stated on events of $\mathcal F_s$. It is the form needed for the one-step dynamic programming identities of discretised versions of the optimal stopping problem (4.13), whose running cost $e^{-(\rho+\delta)t}(\eta_{\varepsilon_t}-2c\bar X_t)$ has no fixed sign.
--
--   **Formalization Note** `Pcond P S j` is $P_j$; regime index `0` is the paper's regime 1. The inner expectation $\Psi_j$ is a Bochner integral; part 1 guarantees that the right-hand side is meaningful.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.13)-(4.14) and Appendix A, proof of Proposition 4.2 ('standard arguments based on strong Markov property')

import Mathlib
import Definitions.hex_91.hex_99.Def_MFIrrev_Equilibrium_StoppingProblem
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem Xbar_markov_set (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) (a p : ℕ) (x : ℝ) (A : Set Ω)
    (hA : MeasurableSet[S.ℱ ((a : ℝ≥0) / 2 ^ p)] A)
    (Φ : (ℝ≥0 → ℝ) → (ℝ≥0 → Fin 2) → ℝ)
    (hΦ : Measurable fun q : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) => Φ q.1 q.2)
    (hint : Integrable (fun ω => Φ (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω)) (P.restrict A)) :
    (∀ j : Fin 2, Integrable (fun ω => ∫ ω', Φ (fun r => Xbar m S
        (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) r ω') (fun r => S.ε r ω') ∂(Pcond P S j))
        (P.restrict (A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j}))) ∧
    ∫ ω in A, Φ (fun r => Xbar m S x ((a : ℝ≥0) / 2 ^ p + r) ω)
        (fun r => S.ε ((a : ℝ≥0) / 2 ^ p + r) ω) ∂P =
      ∑ j : Fin 2, ∫ ω in A ∩ S.ε ((a : ℝ≥0) / 2 ^ p) ⁻¹' {j},
        ∫ ω', Φ (fun r => Xbar m S (Xbar m S x ((a : ℝ≥0) / 2 ^ p) ω) r ω')
          (fun r => S.ε r ω') ∂(Pcond P S j) ∂P := by sorry
end MFIrrev.Equilibrium
