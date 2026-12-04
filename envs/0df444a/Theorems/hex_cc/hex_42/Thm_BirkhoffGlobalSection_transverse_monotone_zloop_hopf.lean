-- Prove2me | Theorems.hex_cc.hex_42.Thm_BirkhoffGlobalSection_transverse_monotone_zloop_hopf
-- name    : BirkhoffGlobalSection.transverse_monotone_zloop_hopf
-- status  : Proved
-- author  : @arleee
-- created : 2026-12-04T18:08:46.910375+00:00
-- url     : https://prove2.me/theorems/cc426f59-f624-5cfd-8405-8ddb5444824d
-- title:
--   Transverse loops with angularly monotone $z$-projection are equivariant transverse Hopf circles
-- statement:
--   Let $\gamma=(z,w):\mathbb R\to\mathbb R^4=\mathbb C^2$ be a smooth loop with antipodal half-period $P>0$, $\gamma(t+P)=-\gamma(t)$, positively transverse to the radial contact form:
--
--   $$\lambda_{\gamma}(\dot\gamma)=\tfrac12\big(w\cdot\dot z-z\cdot\dot w\big)>0 .$$
--
--   Assume its $z$-projection has a smooth polar form $z(t)=\rho(t)e^{i\theta(t)}$ with $\rho>0$, strictly increasing angle $\dot\theta>0$, $\rho(t+P)=\rho(t)$ and $\theta(t+P)=\theta(t)+\pi$. In other words, $z$ turns strictly counterclockwise exactly once per period $2P$. Then the radial projection of $\gamma$ to $S^3$ is antipodally-equivariantly transversely isotopic to the positive standard Hopf circle.
--
--   This is the angularly monotone (astronomically retrograde) case of `leftComponent_transverse_zgraph_loop_hopf`. It needs no energy surface: the loop may lie anywhere in $\mathbb R^4\setminus\{0\}$.
--
--   The isotopy is explicit. First, a rotation carries the standard Hopf circle to the fibre $(e^{i\psi},\,ie^{i\psi})$ over the round $z$-circle. Then, in turn:
--
--   - reparametrize the angle to $\theta(t)$;
--   - scale the $w$-radius to $\rho$;
--   - scale the $z$-radius to $\rho$;
--   - interpolate $w$ linearly to $w(t)$.
--
--   The contact form is linear in $w$ for fixed $z$, and linear in $z$ for fixed $w$. Along the family it equals
--
--   $$(1-p_4)\,RQ\,\dot\psi\;+\;p_4\,\lambda_\gamma(\dot\gamma)>0 .$$
--
--   Strict monotonicity of the angle forces distinct parameters onto distinct rays, so every intermediate loop stays embedded after radial projection.
-- source:
--   Monotone case of the transverse-unknot identification used for retrograde orbits: Joung–van Koert, arXiv:2407.19159v3, Proposition 2.2 (astronomical retrograde condition) and Theorem 1.3 (Hryniewicz's unknotted, self-linking −1 binding criterion). The explicit isotopy is original to this formalization.

import Definitions.hex_9e.hex_fb.Def_BirkhoffGlobalSection_TransverseHopf
open scoped ContDiff

namespace BirkhoffGlobalSection

theorem transverse_monotone_zloop_hopf
    (γ : ℝ → Phase) (P : ℝ) (hP : 0 < P)
    (hsmooth : ContDiff ℝ ∞ γ) (hanti : ∀ t, γ (t + P) = -γ t)
    (htrans : ∀ t, 0 < phaseRadialContact (γ t) (deriv γ t))
    (ρ θ : ℝ → ℝ) (hρ : ContDiff ℝ ∞ ρ) (hθ : ContDiff ℝ ∞ θ)
    (hρpos : ∀ t, 0 < ρ t) (hθmono : ∀ t, 0 < deriv θ t)
    (hpolar : ∀ t, γ t 0 = ρ t * Real.cos (θ t) ∧ γ t 1 = ρ t * Real.sin (θ t))
    (hρper : ∀ t, ρ (t + P) = ρ t) (hθhalf : ∀ t, θ (t + P) = θ t + Real.pi) :
    Nonempty (EquivariantTransverseHopfIsotopy (radialNormalize '' Set.range γ)) := by sorry

end BirkhoffGlobalSection
