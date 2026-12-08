-- Prove2me | Theorems.hex_b5.hex_2c.Thm_TrotterError_proposition_15
-- name    : TrotterError.proposition_15
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:15.827485+00:00
-- url     : https://prove2.me/theorems/b52c5a5b-c0ca-5f05-ab2f-8bf881e79029
-- title:
--   Proposition 15 — first-order Lie-Trotter: ‖S₁(t) − e^{−itH}‖ ≤ (t²/2)Σ_{γ₁}‖[Σ_{γ₂>γ₁}H_{γ₂}, H_{γ₁}]‖
-- statement:
--   Let $H=\sum_{\gamma=1}^{\Gamma}H_\gamma$ with every $H_\gamma$ Hermitian, $t\ge0$ and $S_1(t)=\prod_{\gamma=1}^{\Gamma}e^{-itH_\gamma}=e^{-itH_\Gamma}\cdots e^{-itH_1}$. Then
--   $$\|S_1(t)-e^{-itH}\|\le\frac{t^2}{2}\sum_{\gamma_1=1}^{\Gamma}\Big\|\Big[\sum_{\gamma_2=\gamma_1+1}^{\Gamma}H_{\gamma_2},H_{\gamma_1}\Big]\Big\|.$$
--
--   Differences from the source:
--   - reading: H a Hamiltonian with summands H_γ → every summand H_γ Hermitian; real-time evolution e^{−itH} = exp(t(−iH)); reason: standing assumption of Section 5 and Appendix J (pp. 37, 70): H and its summands are Hermitian
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Proposition 15, p. 38

import Definitions.hex_bb.hex_43.Def_TrotterError_Suzuki

open scoped Matrix.Norms.L2Operator

namespace TrotterError

/-- **Proposition 15** (Tight error bound for the first-order Lie-Trotter formula),
arXiv:1912.08854v3, p. 38. Let `H = Σ_{γ=1}^{Γ} H_γ` be a Hamiltonian (Hermitian summands) and
`t ≥ 0`, and `S₁(t) = ∏_{γ=1}^{Γ} e^{−itH_γ}`. Then
`‖S₁(t) − e^{−itH}‖ ≤ (t²/2) Σ_{γ₁=1}^{Γ} ‖[Σ_{γ₂=γ₁+1}^{Γ} H_{γ₂}, H_{γ₁}]‖` (145). -/
theorem proposition_15 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ℕ} (H : Fin Γ → Op ι)
    (hH : ∀ γ, (H γ).IsHermitian) (t : ℝ) (ht : 0 ≤ t) :
    ‖S1 H t - U t (∑ γ, H γ)‖ ≤
      t ^ 2 / 2 * ∑ γ₁ : Fin Γ,
        ‖comm (∑ γ₂ ∈ Finset.univ.filter (fun γ₂ => γ₁ < γ₂), H γ₂) (H γ₁)‖ := by sorry

end TrotterError
