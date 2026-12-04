-- Prove2me | Theorems.hex_9b.hex_b9.Thm_BirkhoffGlobalSection_leftComponent_transverse_zgraph_loop_hopf
-- name    : BirkhoffGlobalSection.leftComponent_transverse_zgraph_loop_hopf
-- status  : Open
-- author  : @arleee
-- created : 2026-12-04T17:39:17.959346+00:00
-- url     : https://prove2.me/theorems/9bb96a52-26e0-5d0b-add3-e09f64c241a8
-- title:
--   Transverse loops with embedded $z$-projection are equivariant transverse Hopf circles
-- statement:
--   Let $0<\mu<1$ and $-c<h_1(\mu)$, and let $\Sigma=\Sigma_{\mu,c}\subset\mathbb R^4=\{(z,w)\}$ be the selected Levi-Civita component. Let $\gamma:\mathbb R\to\Sigma$ be a smooth loop with antipodal half-period $P>0$:
--
--   $$\gamma(t+P)=-\gamma(t).$$
--
--   Assume:
--
--   - $\gamma$ is injective on $[0,2P)$;
--   - $\gamma$ is positively transverse to the radial contact form, $\lambda_{\gamma}(\dot\gamma)=-\tfrac12\,\omega(\gamma,\dot\gamma)>0$;
--   - its $z$-projection $t\mapsto(\gamma_{z_1},\gamma_{z_2})$ is injective on $[0,2P)$;
--   - the $z$-projection has polar winding exactly $+1$ around the origin over the period $2P$.
--
--   Then the radial projection $N(\gamma)\subset S^3$ is antipodally-equivariantly transversely isotopic to the positive standard Hopf circle:
--
--   $$\text{Nonempty}\bigl(\mathrm{EquivariantTransverseHopfIsotopy}(N(\gamma))\bigr).$$
--
--   This isolates the knot-theoretic content of the retrograde Hopf identification from the dynamics. Over each $z$ in the Hill region, the fibre of $\Sigma$ is a circle in the $w$-plane. A loop whose $z$-projection is an embedded curve around the collision point therefore bounds a disk that is a section over the enclosed Jordan domain, so it is unknotted. The claim is that such a positively transverse unknot has self-linking number $-1$ and is transversely isotopic to the Hopf fibre, equivariantly with respect to $z\mapsto -z$. Liu–Salomão use this classification for the doubled retrograde orbit ("2-unknotted with self-linking number $-1/2$").
--
--   **Formalization note.** The hypotheses are exactly the properties of the closed double lift of a geometric Birkhoff retrograde trajectory. They are verified for the dynamics in the reduction proof of `BirkhoffGlobalSection.geometric_retrograde_leviCivita_transverse_hopf`.
-- source:
--   Liu–Salomão, Finite energy foliations and global dynamics in the restricted three-body problem, arXiv:2506.17867v2, Section 1.4 and Theorem 1.16 (2-unknottedness and self-linking −1/2 of the retrograde orbit); Hryniewicz, Fast finite-energy planes in symplectizations and applications, arXiv:0812.4076v8, Theorem 1.3 (unknotted, self-linking −1 binding criterion); Eliashberg, Legendrian and transversal knots in tight contact 3-manifolds (1993), classification of transverse unknots.

import Definitions.hex_9e.hex_fb.Def_BirkhoffGlobalSection_TransverseHopf
open scoped ContDiff

namespace BirkhoffGlobalSection

theorem leftComponent_transverse_zgraph_loop_hopf
    (μ c : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hc : belowFirstCriticalValue μ c)
    (γ : ℝ → Phase) (P : ℝ) (hP : 0 < P)
    (hmem : ∀ t, γ t ∈ leftEnergyComponent μ c)
    (hsmooth : ContDiff ℝ ∞ γ)
    (hanti : ∀ t, γ (t + P) = -γ t)
    (hinj : Set.InjOn γ (Set.Ico 0 (2 * P)))
    (htrans : ∀ t, 0 < phaseRadialContact (γ t) (deriv γ t))
    (hzinj : Set.InjOn (fun t => (![γ t 0, γ t 1] : Plane)) (Set.Ico 0 (2 * P)))
    (hzwind : HasPolarWinding (fun t => (![γ t 0, γ t 1] : Plane)) (2 * P) 1) :
    Nonempty (EquivariantTransverseHopfIsotopy (radialNormalize '' Set.range γ)) := by sorry

end BirkhoffGlobalSection
