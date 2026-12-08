-- Prove2me | Theorems.hex_86.hex_fe.Thm_L1HamSim_theorem_12
-- name    : L1HamSim.theorem_12
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:48:54.951878+00:00
-- url     : https://prove2.me/theorems/86fe8267-77ff-50d6-8737-766aafe9f60c
-- title:
--   Theorem 12 (averaging by continuous qDRIFT): $\|\mathcal E_{\mathrm{av}}(t)-\mathcal U(t,0)\|_\diamond\le4\|H\|_{\infty,1}^2$
-- statement:
--   Let $t>0$ and let $H(\tau)$, $0\le\tau\le t$, be a Hermitian-valued time-dependent Hamiltonian that is continuous and nonzero everywhere on $[0,t]$. Let $E_{\mathrm{av}}(t)=e^{-itH_{\mathrm{av}}}$, $H_{\mathrm{av}}=\frac1t\int_0^tH$, with channel $\mathcal E_{\mathrm{av}}(t)(\rho)=E_{\mathrm{av}}(t)\rho E_{\mathrm{av}}(t)^\dagger$, and let $\mathcal U(t,0)$ be the continuous qDRIFT channel (165), $\mathcal U(t,0)(\rho)=\int_0^td\tau\,p(\tau)e^{-iH(\tau)/p(\tau)}\rho\,e^{iH(\tau)/p(\tau)}$, $p(\tau)=\|H(\tau)\|_\infty/\|H\|_{\infty,1}$. Then
--   $$\|\mathcal E_{\mathrm{av}}(t)-\mathcal U(t,0)\|_\diamond\le4\|H\|_{\infty,1}^2$$
--   (unhalved diamond norm (17); the constant is 4, improving the 8 of (167)).
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Mat n = Matrix (Fin n) (Fin n) ℂ; channels are functions Mat n → Mat n; reason: H ≅ ℂ^n; same operators and the same linear maps
--   - encoding: H(τ) a time-dependent Hamiltonian defined for 0 ≤ τ ≤ t → H : ℝ → Mat n with H τ Hermitian for τ ∈ [0,t]; values outside [0,t] are never used; reason: a Hamiltonian is a Hermitian operator; every quantity of the statement depends only on H on [0,t]
--   - reading: t unconstrained ('defined for 0 ≤ τ ≤ t') → 0 < t; reason: at t = 0, ‖H‖_{∞,1} = 0, p(τ) = 0/0 is undefined, and an integral over [0,0] makes the qDRIFT channel the zero map, so the printed bound would compare the identity channel with 0; 'p(τ) is a probability density' (p. 14) presupposes a nondegenerate interval
--   - encoding: E_av(t) := e^{−itH_av} and its channel ℰ_av(t)(ρ) = E_av(t)ρE_av(t)† → NormedSpace.exp (−(i·t) • avgHam H t), adMap of it; reason: same matrix exponential and the same channel
--   - encoding: ‖H‖_{∞,1} = ∫_0^t dτ ‖H(τ)‖_∞, spectral norm ‖·‖_∞ (Eqs. (10)-(11)) → ∫ τ in 0..t, specNorm (H τ), specNorm = operator norm on Euclidean ℂ^n (Mathlib L2Operator norm); reason: same quantity; the integrand is integrable under the hypotheses
--   - encoding: ‖ℰ‖_⋄ = max{‖(ℰ ⊗ 1_H)(B)‖₁ : ‖B‖₁ ≤ 1}, B on H ⊗ H (Eq. (17)) → published RandomDimReduction.Channel.diamond of the difference map: reference of the input dimension on the left, unhalved trace norm, value in [0,∞]; the bound is compared through ENNReal.ofReal; reason: swapping the tensor factors is a unitary conjugation of B and of the output and preserves trace norms; the supremum is finite and attained for linear maps; the right-hand side is nonnegative
-- source:
--   arXiv:1906.07115v2, Theorem 12, p. 39

import Mathlib
import Definitions.hex_89.hex_d5.Def_L1HamSim_Evolution
import Definitions.hex_60.hex_ce.Def_L1HamSim_Channels
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace L1HamSim

/-- Theorem 12 (Hamiltonian averaging by continuous qDRIFT), arXiv:1906.07115v2, p. 39,
Eq. (166). Let `t > 0` and let `H(τ)`, `0 ≤ τ ≤ t`, be Hermitian, continuous and nonzero
everywhere; `ℰ_av(t)(ρ) = E_av(t) ρ E_av(t)†` with `E_av(t) = e^{−itH_av}`, and `U(t, 0)` the
continuous qDRIFT channel (165) (`p(τ) = ‖H(τ)‖_∞ / ‖H‖_{∞,1}`). Then
`‖ℰ_av(t) − U(t, 0)‖_⋄ ≤ 4 ‖H‖_{∞,1}²`. -/
theorem theorem_12 {n : ℕ} (H : ℝ → Mat n) (t : ℝ) (ht : 0 < t)
    (hcont : ContinuousOn H (Set.Icc 0 t))
    (hHerm : ∀ τ ∈ Set.Icc 0 t, (H τ).IsHermitian)
    (hne : ∀ τ ∈ Set.Icc 0 t, H τ ≠ 0) :
    RandomDimReduction.Channel.diamond
        (fun ρ => adMap (NormedSpace.exp (-(Complex.I * (t : ℂ)) • avgHam H t)) ρ -
          qdriftChannel H t 0 ρ) ≤
      ENNReal.ofReal (4 * (∫ τ in (0 : ℝ)..t, specNorm (H τ)) ^ 2) := by sorry

end L1HamSim
