-- Prove2me | Theorems.hex_d3.hex_d3.Thm_InfoCausalityTLM_eq_A23
-- name    : InfoCausalityTLM.eq_A23
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:14:37.397652+00:00
-- url     : https://prove2.me/theorems/d3d33ec7-722d-51ec-afab-be2004b496ee
-- title:
--   Eq. (A23) — generalized IC gives a non-positive quadratic form in $(\kappa_0,\kappa_1)$
-- statement:
--   Let $P$ be a binary non-signaling box with non-deterministic marginals ($|\langle a_x\rangle|<1$, $|\langle b_y\rangle|<1$) that satisfies generalized information causality (2) for the parity protocol family. Then for every $\varepsilon\in[-1,1]$ and all $\kappa_0,\kappa_1\in\mathbb R$,
--
--   $$
--   \kappa_0^2\Big(D_{0,0}^2\big(\tfrac{1+\varepsilon}{2}\big)^2+D_{0,1}^2\tfrac{1-\varepsilon^2}{4}-\tfrac{1+\varepsilon}{2}\Big)
--   +\kappa_1^2\Big(D_{1,0}^2\big(\tfrac{1-\varepsilon}{2}\big)^2+D_{1,1}^2\tfrac{1-\varepsilon^2}{4}-\tfrac{1-\varepsilon}{2}\Big)
--   +2\kappa_0\kappa_1\tfrac{1-\varepsilon^2}{4}\big(D_{0,0}D_{1,0}-D_{0,1}D_{1,1}\big)\le0 .
--   $$
--
--   Differences from the source:
--   - encoding: the correlators $D_{x,y}$ of Eq. (4) and the channel (A12) → hypothesis $|\langle a_x\rangle|<1$, $|\langle b_y\rangle|<1$; reason: nondegeneracy condition that excludes only the boxes for which (4) and (A12) are undefined (the paper's "nonzero local marginals", p. 3)
-- source:
--   Gachechiladze and Miklin, Information Causality Characterizes the Set of Quantum Correlations in the Simplest Bell Scenario, arXiv:2609.10508v1, Eq. (A23), p. 7

import Mathlib
import Definitions.hex_69.hex_5c.Def_InfoCausalityTLM_Box
import Definitions.hex_ae.hex_e0.Def_InfoCausalityTLM_Protocol

namespace InfoCausalityTLM

/-- Gachechiladze and Miklin, arXiv:2609.10508v1, Eq. (A23), p. 7: for a non-signaling box with
non-deterministic marginals satisfying generalized IC (2) for the parity protocol family, every
`ε ∈ [−1, 1]` and all `κ₀, κ₁ ∈ ℝ`,
`κ₀² (D²_{0,0} ((1+ε)/2)² + D²_{0,1} (1−ε²)/4 − (1+ε)/2)
 + κ₁² (D²_{1,0} ((1−ε)/2)² + D²_{1,1} (1−ε²)/4 − (1−ε)/2)
 + 2 κ₀ κ₁ (1−ε²)/4 (D_{0,0} D_{1,0} − D_{0,1} D_{1,1}) ≤ 0`. -/
theorem eq_A23 (P : Behaviour) (hP : IsNSBox P) (hnd : NondetMarginals P)
    (hGIC : ParityGIC P) (ε : ℝ) (hε0 : -1 ≤ ε) (hε1 : ε ≤ 1) (κ₀ κ₁ : ℝ) :
    κ₀ ^ 2 * (D P 0 0 ^ 2 * ((1 + ε) / 2) ^ 2 + D P 0 1 ^ 2 * ((1 - ε ^ 2) / 4) - (1 + ε) / 2)
      + κ₁ ^ 2 * (D P 1 0 ^ 2 * ((1 - ε) / 2) ^ 2 + D P 1 1 ^ 2 * ((1 - ε ^ 2) / 4)
          - (1 - ε) / 2)
      + 2 * κ₀ * κ₁ * ((1 - ε ^ 2) / 4) * (D P 0 0 * D P 1 0 - D P 0 1 * D P 1 1) ≤ 0 := by sorry

end InfoCausalityTLM
