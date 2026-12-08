-- Prove2me | Theorems.hex_d4.hex_ba.Thm_TrotterError_proposition_16
-- name    : TrotterError.proposition_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:03:39.529127+00:00
-- url     : https://prove2.me/theorems/d4bad5f6-628e-5ad7-93ee-306c17feb871
-- title:
--   Proposition 16 — second-order Suzuki: ‖S₂(t) − e^{−itH}‖ ≤ (t³/12)Σ‖[ΣH,[ΣH,H_{γ₁}]]‖ + (t³/24)Σ‖[H_{γ₁},[H_{γ₁},ΣH]]‖
-- statement:
--   Let $H=\sum_{\gamma=1}^{\Gamma}H_\gamma$ with every $H_\gamma$ Hermitian, $t\ge0$ and $S_2(t)=\prod_{\gamma=\Gamma}^{1}e^{-i\frac t2H_\gamma}\prod_{\gamma=1}^{\Gamma}e^{-i\frac t2H_\gamma}$. Then
--   $$\|S_2(t)-e^{-itH}\|\le\frac{t^3}{12}\sum_{\gamma_1=1}^{\Gamma}\Big\|\Big[\sum_{\gamma_3>\gamma_1}H_{\gamma_3},\Big[\sum_{\gamma_2>\gamma_1}H_{\gamma_2},H_{\gamma_1}\Big]\Big]\Big\|+\frac{t^3}{24}\sum_{\gamma_1=1}^{\Gamma}\Big\|\Big[H_{\gamma_1},\Big[H_{\gamma_1},\sum_{\gamma_2>\gamma_1}H_{\gamma_2}\Big]\Big]\Big\|.$$
--
--   Differences from the source:
--   - reading: H a Hamiltonian with summands H_γ → every summand H_γ Hermitian; real-time evolution e^{−itH} = exp(t(−iH)); reason: standing assumption of Section 5 and Appendix J (pp. 37, 70): H and its summands are Hermitian
--   - encoding: operators on a finite-dimensional Hilbert space, spectral norm → complex square matrices `Op ι = Matrix ι ι ℂ` over a finite index type, Mathlib's L2 operator norm (`Matrix.Norms.L2Operator`); summands, stages and other indices 0-based (`Fin Γ`); reason: Section 2.1 (p. 9) fixes exactly this setting; 0-based indices are a relabelling
-- source:
--   Childs, Su, Tran, Wiebe, Zhu, A Theory of Trotter Error, arXiv:1912.08854v3, Proposition 16, p. 39

import Definitions.hex_bb.hex_43.Def_TrotterError_Suzuki

open scoped Matrix.Norms.L2Operator

namespace TrotterError

/-- **Proposition 16** (Tight error bound for the second-order Suzuki formula),
arXiv:1912.08854v3, p. 39. Let `H = Σ_{γ=1}^{Γ} H_γ` be a Hamiltonian (Hermitian summands),
`t ≥ 0`, and `S₂(t) = ∏_{γ=Γ}^{1} e^{−i(t/2)H_γ} ∏_{γ=1}^{Γ} e^{−i(t/2)H_γ}`. Then
`‖S₂(t) − e^{−itH}‖ ≤ (t³/12) Σ_{γ₁} ‖[Σ_{γ₃>γ₁} H_{γ₃}, [Σ_{γ₂>γ₁} H_{γ₂}, H_{γ₁}]]‖
  + (t³/24) Σ_{γ₁} ‖[H_{γ₁}, [H_{γ₁}, Σ_{γ₂>γ₁} H_{γ₂}]]‖` (152). -/
theorem proposition_16 {ι : Type} [Fintype ι] [DecidableEq ι] {Γ : ℕ} (H : Fin Γ → Op ι)
    (hH : ∀ γ, (H γ).IsHermitian) (t : ℝ) (ht : 0 ≤ t) :
    ‖S2 H t - U t (∑ γ, H γ)‖ ≤
      t ^ 3 / 12 * ∑ γ₁ : Fin Γ,
          ‖comm (∑ γ₃ ∈ Finset.univ.filter (fun γ₃ => γ₁ < γ₃), H γ₃)
            (comm (∑ γ₂ ∈ Finset.univ.filter (fun γ₂ => γ₁ < γ₂), H γ₂) (H γ₁))‖ +
        t ^ 3 / 24 * ∑ γ₁ : Fin Γ,
          ‖comm (H γ₁) (comm (H γ₁) (∑ γ₂ ∈ Finset.univ.filter (fun γ₂ => γ₁ < γ₂), H γ₂))‖ := by sorry

end TrotterError
