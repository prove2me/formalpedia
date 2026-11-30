-- Prove2me | Theorems.hex_91.hex_6a.Thm_herglotz_dirichlet_pole
-- name    : herglotz_dirichlet_pole
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T19:39:13.569041+00:00
-- url     : https://prove2.me/theorems/916accce-9ee8-5c96-aacb-e9b2771d285e
-- title:
--   herglotz dirichlet pole: herglotz dirichlet pole
-- statement:
--   **Herglotz approximation of a Dirichlet pole.**
--   Suppose `k² = λ_j(F(r_*𝔻))` for every index `j` in a finite set `J` of indices `≥ 1`. For every
--   constant `C` and every nonresonant radius `r < r_*` sufficiently close to `r_*` there are
--   Herglotz densities `a_1, …, a_{#J}` such that every nonzero combination `u = u_{Σ c_i a_i}` has
--   boundary trace `h = u ∘ γ_r` (`γ_r(θ) = F(r e^{iθ})`) with
--   `⟪h, Λ_r h⟫ - ⟪h, i ∂_θ h⟫ < -C ‖h‖²_{L²}`,
--   where `Λ_r h = |γ_r'| ∂_ν u ∘ γ_r = D u(γ_r)(-i γ_r')` is the conormal derivative of `u` and
--   `∂_θ h = D u(γ_r)(γ_r')`.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2661-L2686
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L2661-L2686

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace ComplexConjugate
open MeasureTheory Set Real Metric Complex Filter Topology

theorem herglotz_dirichlet_pole (F : ℂ → ℂ) (U : Set ℂ) (hU : IsOpen U)
    (hDU : closedBall (0 : ℂ) 1 ⊆ U) (hF : DifferentiableOn ℂ F U) (hinj : InjOn F U)
    {k : ℝ} (hk : 0 < k) {rs : ℝ} (hrs : rs ∈ Ioc (0 : ℝ) 1) (J : Finset ℕ)
    (hJ : ∀ j ∈ J, 1 ≤ j ∧ dirichletEigenvalue (F '' ball 0 rs) j = ENNReal.ofReal (k ^ 2))
    (C : ℝ) :
    ∀ᶠ r in 𝓝[<] rs,
      (∀ j : ℕ, 1 ≤ j → dirichletEigenvalue (F '' ball 0 r) j ≠ ENNReal.ofReal (k ^ 2)) →
      ∃ a : Fin J.card → CircFun, ∀ c : Fin J.card → ℂ, c ≠ 0 →
        C * ∫ θ in (0 : ℝ)..(2 * π),
            ‖herglotzWave k (∑ i, c i • a i) (F (r * exp (θ * I)))‖ ^ 2 <
          -(∫ θ in (0 : ℝ)..(2 * π),
            conj (herglotzWave k (∑ i, c i • a i) (F (r * exp (θ * I)))) *
              (fderiv ℝ (herglotzWave k (∑ i, c i • a i)) (F (r * exp (θ * I)))
                  (-I * dAng F r θ) -
                I * fderiv ℝ (herglotzWave k (∑ i, c i • a i)) (F (r * exp (θ * I)))
                  (dAng F r θ))).re := by sorry
