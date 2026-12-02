-- Prove2me | Theorems.hex_6f.hex_81.Thm_DynPrincipalAgent_HJB_Lbar_bilipschitz
-- name    : DynPrincipalAgent.HJB.Lbar_bilipschitz
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T07:04:25.22516+00:00
-- url     : https://prove2.me/theorems/6f8113b0-3442-5477-b868-a1dff232cac8
-- title:
--   The upper barrier $\overline L^\theta$ is increasing and $\Lambda_0$-Lipschitz
-- statement:
--   Let the model data satisfy Assumption 2.2, and recall the upper barrier ((2.17))
--   $$\overline L^\theta_t=\int_t^T f(\theta;s,C_0)\,ds .$$
--   For every type $\theta$ and all times $0\le s\le t\le T$,
--   $$\frac{t-s}{\Lambda_0}\;\le\;\overline L^\theta_t-\overline L^\theta_s\;\le\;\Lambda_0\,(t-s).$$
--
--   In particular $t\mapsto\overline L^\theta_t$ is strictly increasing and $\Lambda_0$-Lipschitz on $[0,T]$, with $\overline L^\theta_T=0$, so $-\Lambda_0(T-t)\le\overline L^\theta_t\le-(T-t)/\Lambda_0$. This is the regularity of the upper boundary $\{x=\overline L^\theta_t\}$ of the domain $D_\theta$ on which the principal's value function and its HJB equation (4.6) live.
--
--   **Formalization Note** The bounds $-\Lambda_0\le f(\theta;s,C_0)\le-1/\Lambda_0$ of Assumption 2.2 (i) hold only for $s\in[0,T]$, so both times are required to lie in $[0,T]$; joint measurability of $f$ makes the integrand measurable in $s$.
-- source:
--   J. Zhang and Z. Zhu, A Dynamic Principal Agent Problem with One-sided Commitment, arXiv:2208.06473v3, p. 10, eq. (2.17) (upper barrier) together with Assumption 2.2 (i), p. 8.

import Mathlib
import Definitions.hex_d8.hex_92.Def_DynPrincipalAgent_HJB_Model

open MeasureTheory Set Filter Topology
open scoped NNReal

namespace DynPrincipalAgent.HJB
theorem Lbar_bilipschitz {Θ : Type} [MeasurableSpace Θ] (M : Model Θ) (hM : M.A22) (θ : Θ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ M.T) :
    (t - s) / M.Λ₀ ≤ M.Lbar θ t - M.Lbar θ s ∧ M.Lbar θ t - M.Lbar θ s ≤ M.Λ₀ * (t - s) := by sorry
end DynPrincipalAgent.HJB
