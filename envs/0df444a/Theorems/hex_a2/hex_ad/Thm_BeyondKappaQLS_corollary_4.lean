-- Prove2me | Theorems.hex_a2.hex_ad.Thm_BeyondKappaQLS_corollary_4
-- name    : BeyondKappaQLS.corollary_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T06:28:10.736807+00:00
-- url     : https://prove2.me/theorems/a2ad734f-3f61-5a8a-a550-4f5d37a0a9ca
-- title:
--   Corollary 4 (the truncated solution is within $2\varepsilon$ of $|x\rangle$)
-- statement:
--   Let $A$ be an invertible complex $N\times N$ matrix with $\|A\|\le1$, $|b\rangle$ a unit vector, $x=A^{-1}|b\rangle$, $|x\rangle=x/\|x\|$, and $0<\varepsilon<1$. For every upper bound $\alpha_{\kappa_{\mathrm{eff}}}\ge\kappa_{\mathrm{eff}}$ on the effective condition number (Theorem 1),
--   $$\Big\|\frac{\Pi_{\mathrm{right},[\alpha_{\kappa_{\mathrm{eff}}}^{-1},1]}x}{\|\Pi_{\mathrm{right},[\alpha_{\kappa_{\mathrm{eff}}}^{-1},1]}x\|}-|x\rangle\Big\|\le2\varepsilon.\qquad(62)$$
--
--   Differences from the source:
--   - encoding: an invertible square matrix A, vectors |b⟩, x → A : Matrix (Fin N) (Fin N) ℂ, vectors Fin N → ℂ, every N; reason: the paper's finite-dimensional setting; same objects
--   - encoding: the assumptions of Theorem 1 (singular values 0 < κ⁻¹ ≤ σ_j ≤ 1) → IsUnit A and ‖A‖ ≤ 1; reason: κ plays no role in (62); any invertible A has some such κ
--   - encoding: Π_right,S = Σ_{σ_j∈S}|v_j⟩⟨v_j|, Π_left,S = Σ_{σ_j∈S}|u_j⟩⟨u_j| from an SVD → 1_S(√(A†A)), 1_S(√(AA†)) by the Hermitian functional calculus; reason: equal to the paper's sums for every SVD (also with repeated singular values); basis-independent
-- source:
--   Dalzell, Li and Su, arXiv:2607.07691v2, Corollary 4, p. 22

import Mathlib
import Definitions.hex_30.hex_2e.Def_BeyondKappaQLS_SVD

set_option autoImplicit false

open Matrix

namespace BeyondKappaQLS

/-- **Corollary 4** (arXiv:2607.07691v2, p. 22). Under the assumptions of Theorem 1 (`A`
invertible with `‖A‖ ≤ 1`, `|b⟩` a unit vector, `x = A⁻¹|b⟩`, `0 < ε < 1`), for every upper bound
`α_κeff ≥ κ_eff` on the effective condition number,
`‖Π_right,[α_κeff⁻¹,1] x / ‖Π_right,[α_κeff⁻¹,1] x‖ − |x⟩‖ ≤ 2ε` (62). -/
theorem corollary_4 {N : ℕ} (A : Matrix (Fin N) (Fin N) ℂ) (hA : IsUnit A) (hA1 : opNorm A ≤ 1)
    (b : Fin N → ℂ) (hb : vnorm b = 1) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (α : ℝ) (hα : effCond A b ε ≤ α) :
    vnorm (normalize (svProjRight A (Set.Icc α⁻¹ 1) *ᵥ solution A b) -
      normalize (solution A b)) ≤ 2 * ε := by sorry

end BeyondKappaQLS
