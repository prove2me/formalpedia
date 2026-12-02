-- Prove2me | Theorems.hex_77.hex_9f.Thm_SmoothAmbEq_Gaussian_appendix_F_T_alpha_lower_bound
-- name    : SmoothAmbEq.Gaussian.appendix_F_T_alpha_lower_bound
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-01T16:23:52.712196+00:00
-- url     : https://prove2.me/theorems/779f0e32-b014-5050-b9c8-8cb335e0cffd
-- title:
--   $T_\alpha\ge T+\sigma_0^{-2}\sigma^2$ for $\alpha\in(0,1)$
-- statement:
--   Let $\psi(x)=e^{\frac{x}{1-x}}(1-x)^{\frac{\alpha-2}{\alpha-1}}(1-\alpha x)^{\frac{\alpha}{\alpha-1}}$, $\Psi(x)=\int_0^x\psi(s)^{-1}ds$, and $T_\alpha=\sigma^2\zeta(T)^{-1}\Psi(1)$, as in the proof of Proposition 5.4.
--
--   **Claim.** If $\alpha\in(0,1)$, then
--   $$T_\alpha\ \ge\ \big(T+\sigma_0^{-2}\sigma^2\big)\int_0^\infty e^{-x}\,dx\ =\ T+\sigma_0^{-2}\sigma^2 .$$
--
--   In particular $T_\alpha>T$, so the reversed equation (F.11) has a solution $\bar m_2(t)=\Psi^{-1}(\sigma^{-2}\zeta(T)t)$ on all of $[0,T]$ with values in $[0,1)$. This proves Proposition 5.4(c) for $\alpha\in(0,1)$.
--
--   **Formalization Note** The proof uses the representation $T_\alpha=(T+\sigma_0^{-2}\sigma^2)\int_0^\infty e^{-x}(1+(1-\alpha)x)^{\frac{\alpha}{1-\alpha}}dx$ (`appendix_F_T_alpha`). The integrand is at least $e^{-x}$ and at most $e^{-(1-\alpha)x}$, so it is integrable and the comparison is a comparison of Bochner integrals.
-- source:
--   Guan, Liang, Xia, Equilibrium Portfolio Selection for Smooth Ambiguity Preferences, arXiv:2302.08181v1, Appendix F (Proof of Proposition 5.4): 'In the case of α ∈ (0,1), we have T_α ≥ (T + σ₀^{-2}σ²)∫₀^∞ e^{-x}dx = T + σ₀^{-2}σ²'

import Mathlib
import Definitions.hex_19.hex_27.Def_SmoothAmbEq_Gaussian_Model
import Definitions.hex_1a.hex_0b.Def_SmoothAmbEq_Gaussian_Candidate

open Set MeasureTheory

namespace SmoothAmbEq.Gaussian

/-- Appendix F (proof of Proposition 5.4), case `α ∈ (0, 1)`:
`T_α = σ² ζ(T)⁻¹ Ψ(1) ≥ (T + σ₀⁻²σ²) ∫₀^∞ e^{-x} dx = T + σ₀⁻²σ²`. -/
theorem appendix_F_T_alpha_lower_bound (M : Model) (hα0 : 0 < M.α) (hα1 : M.α < 1) :
    M.T + M.σ ^ 2 / M.σ₀ ^ 2 ≤ M.σ ^ 2 * (M.ζ M.T)⁻¹ * Ψ M 1 := by
  sorry

end SmoothAmbEq.Gaussian
