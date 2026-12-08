-- Prove2me | Theorems.hex_56.hex_1d.Thm_L1HamSim_theorem_11_prime
-- name    : L1HamSim.theorem_11_prime
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:49:07.681482+00:00
-- url     : https://prove2.me/theorems/561dcede-6073-5f81-b626-676fc2049b55
-- title:
--   Theorem 11′ (averaging, diamond norm): $\|\mathcal E(t,0)-\mathcal E_{\mathrm{av}}(t)\|_\diamond\le4\|H\|_{\infty,1}^2$
-- statement:
--   Let $t>0$ and let $H(\tau)$, $0\le\tau\le t$, be a Hermitian-valued time-dependent Hamiltonian that is continuous and nonzero everywhere on $[0,t]$. With $E(t,0)=\exp_{\mathcal T}(-i\int_0^tH)$, $E_{\mathrm{av}}(t)=e^{-itH_{\mathrm{av}}}$, $H_{\mathrm{av}}=\frac1t\int_0^tH$, and the channels $\mathcal E(t,0)(\rho)=E(t,0)\rho E(t,0)^\dagger$, $\mathcal E_{\mathrm{av}}(t)(\rho)=E_{\mathrm{av}}(t)\rho E_{\mathrm{av}}(t)^\dagger$,
--   $$\|\mathcal E(t,0)-\mathcal E_{\mathrm{av}}(t)\|_\diamond\le4\|H\|_{\infty,1}^2$$
--   (unhalved diamond norm (17)).
--
--   Differences from the source:
--
--   - encoding: operators on a finite-dimensional Hilbert space H → Mat n = Matrix (Fin n) (Fin n) ℂ; channels are functions Mat n → Mat n; reason: H ≅ ℂ^n; same operators and the same linear maps
--   - encoding: E(t,0) = expT(−i∫_0^t dτ H(τ)), the solution of the Schrödinger equation (3), with channel ℰ(t,0)(ρ) = E(t,0)ρE†(t,0) → evol H t 0 = the value at t of the continuous solution of the integral equation (5), E(τ) = I − i∫_0^τ H(σ)E(σ)dσ; evolChannel H t 0 ρ = E ρ E†; reason: the paper states that E(t,0) satisfies (5) equivalently (p. 5); for H integrable on [0,t] the solution of (5) exists and is unique, and (5) also covers the finitely many discontinuities allowed in Section 3, where no derivative exists
--   - encoding: H(τ) a time-dependent Hamiltonian defined for 0 ≤ τ ≤ t → H : ℝ → Mat n with H τ Hermitian for τ ∈ [0,t]; values outside [0,t] are never used; reason: a Hamiltonian is a Hermitian operator; every quantity of the statement depends only on H on [0,t]
--   - encoding: t unconstrained, H_av := (1/t)∫_0^t dτ H(τ) → 0 < t, avgHam H t = t⁻¹ • ∫ τ in 0..t, H τ; reason: H_av is undefined at t = 0; at t > 0 this is the printed definition
--   - encoding: E_av(t) := e^{−itH_av} and its channel ℰ_av(t)(ρ) = E_av(t)ρE_av(t)† → NormedSpace.exp (−(i·t) • avgHam H t), adMap of it; reason: same matrix exponential and the same channel
--   - encoding: ‖H‖_{∞,1} = ∫_0^t dτ ‖H(τ)‖_∞, spectral norm ‖·‖_∞ (Eqs. (10)-(11)) → ∫ τ in 0..t, specNorm (H τ), specNorm = operator norm on Euclidean ℂ^n (Mathlib L2Operator norm); reason: same quantity; the integrand is integrable under the hypotheses
--   - encoding: ‖ℰ‖_⋄ = max{‖(ℰ ⊗ 1_H)(B)‖₁ : ‖B‖₁ ≤ 1}, B on H ⊗ H (Eq. (17)) → published RandomDimReduction.Channel.diamond of the difference map: reference of the input dimension on the left, unhalved trace norm, value in [0,∞]; the bound is compared through ENNReal.ofReal; reason: swapping the tensor factors is a unitary conjugation of B and of the output and preserves trace norms; the supremum is finite and attained for linear maps; the right-hand side is nonnegative
-- source:
--   arXiv:1906.07115v2, Theorem 11′, p. 39

import Mathlib
import Definitions.hex_89.hex_d5.Def_L1HamSim_Evolution
import Definitions.hex_60.hex_ce.Def_L1HamSim_Channels
import Definitions.hex_d2.hex_f3.Def_RandomDimReduction_Channel_Diamond

set_option autoImplicit false

open scoped Matrix Matrix.Norms.L2Operator ENNReal

noncomputable section

namespace L1HamSim

/-- Theorem 11′ (Hamiltonian simulation by averaging (diamond-norm distance)),
arXiv:1906.07115v2, p. 39, Eq. (164). Let `t > 0` and let `H(τ)`, `0 ≤ τ ≤ t`, be Hermitian,
continuous and nonzero everywhere; `E_av(t) = e^{−itH_av}`, `H_av = (1/t) ∫_0^t H`. With the
channels `ℰ(t, 0)(ρ) = E(t, 0) ρ E(t, 0)†` and `ℰ_av(t)(ρ) = E_av(t) ρ E_av(t)†`,
`‖ℰ(t, 0) − ℰ_av(t)‖_⋄ ≤ 4 ‖H‖_{∞,1}²`. -/
theorem theorem_11_prime {n : ℕ} (H : ℝ → Mat n) (t : ℝ) (ht : 0 < t)
    (hcont : ContinuousOn H (Set.Icc 0 t))
    (hHerm : ∀ τ ∈ Set.Icc 0 t, (H τ).IsHermitian)
    (hne : ∀ τ ∈ Set.Icc 0 t, H τ ≠ 0) :
    RandomDimReduction.Channel.diamond
        (fun ρ => evolChannel H t 0 ρ -
          adMap (NormedSpace.exp (-(Complex.I * (t : ℂ)) • avgHam H t)) ρ) ≤
      ENNReal.ofReal (4 * (∫ τ in (0 : ℝ)..t, specNorm (H τ)) ^ 2) := by sorry

end L1HamSim
