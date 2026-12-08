-- Prove2me | Theorems.hex_6b.hex_fb.Thm_MFIrrev_Equilibrium_M_shift_functional
-- name    : MFIrrev.Equilibrium.M_shift_functional
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-08T19:23:41.813005+00:00
-- url     : https://prove2.me/theorems/6bfb8387-b161-5eaa-978b-314c8bea44f9
-- title:
--   Flow property: the Itô integral $\int\sigma_{\varepsilon}dB$ is a shift-compatible functional of $(B,\varepsilon)$
-- statement:
--   Work in the regime-switching setting of Section 2, and let $M_t=\int_0^t\sigma_{\varepsilon_u}\,dB_u$ be the Itô integral in the explicit solution (4.14) of $\bar X$, with continuous paths. Let $W=\mathbb R^{[0,\infty)}\times\{1,2\}^{[0,\infty)}$ be the path space of the pair $(B,\varepsilon)$ with its product $\sigma$-algebra.
--
--   **Claim.** There is a measurable map $\mathcal M:W\to\mathbb R^{[0,\infty)}$ such that for every dyadic time $s=a/2^p$ ($a,p\in\mathbb N$), almost surely,
--
--   $$M_{s+r}-M_s=\mathcal M\big((B_{s+u}-B_s)_{u\ge0},\ (\varepsilon_{s+u})_{u\ge0}\big)(r)\qquad\text{for all }r\ge0.$$
--
--   In particular (case $s=0$) $M=\mathcal M(B-B_0,\varepsilon)$ a.s. Hence the increments of $M$ after a dyadic time $s$ are the same measurable functional of the shifted driving pair as $M$ itself is of the original pair. Consequently $\bar X_{s+r}=\bar X_s\cdot\bar X^{(s)}_r$, where $\bar X^{(s)}$ is built from the shifted pair exactly as $\bar X$ with $x=1$ is built from $(B,\varepsilon)$. This flow property, combined with the Markov property of $(B,\varepsilon)$, gives the dynamic programming principle for the stopping problem (4.13) in the proof of Proposition 4.2.
--
--   **Formalization Note** The functional is a single $\mathcal M$, independent of $s$; the a.s. identity is stated for each dyadic $s$ separately.
-- source:
--   Aïd–Basei–Ferrari, Mean-field equilibrium with irreversible investment and regime switching, eq. (4.14) (explicit solution of the SDE for X̄) and Appendix A, proof of Proposition 4.2 ('standard arguments based on strong Markov property')

import Mathlib
import Definitions.hex_09.hex_af.Def_MFIrrev_Equilibrium_Model
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology

namespace MFIrrev.Equilibrium
theorem M_shift_functional (m : Params) {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (S : Setting Ω) (hS : IsSetting m P S) :
    ∃ Mf : (ℝ≥0 → ℝ) × (ℝ≥0 → Fin 2) → ℝ≥0 → ℝ, Measurable Mf ∧
      ∀ a p : ℕ, ∀ᵐ ω ∂P, ∀ r : ℝ≥0,
        S.M ((a : ℝ≥0) / 2 ^ p + r) ω - S.M ((a : ℝ≥0) / 2 ^ p) ω =
          Mf (fun u => S.B ((a : ℝ≥0) / 2 ^ p + u) ω - S.B ((a : ℝ≥0) / 2 ^ p) ω,
            fun u => S.ε ((a : ℝ≥0) / 2 ^ p + u) ω) r := by sorry
end MFIrrev.Equilibrium
