-- Prove2me | Theorems.hex_ac.hex_98.Thm_GaussConstCopies_theorem_4_1
-- name    : GaussConstCopies.theorem_4_1
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:36.599714+00:00
-- url     : https://prove2.me/theorems/ac985aef-1a69-5c67-a0e6-0aedb62433a3
-- title:
--   Theorem 4.1 — the Kac walk on $S^2$ has spectral gap $5/12$; $\mathrm{spec}(T_\pi)\subseteq[0,\tfrac7{12}]\cup\{1\}$ for every representation
-- statement:
--   **(a)** Let $K$ be the transition operator of the Kac walk on $S^2$ on $L^2(S^2)$ (surface measure): $(Kf)(x)=\tfrac13\sum_a\tfrac1{2\pi}\int_0^{2\pi}f(R_a(\theta)x)\,d\theta$, with $R_a(\theta)$ the rotation by $\theta$ about the $a$-th coordinate axis. Then $K$ has spectral gap $5/12$:
--   $$1\in\mathrm{spec}(K),\qquad\tfrac7{12}\in\mathrm{spec}(K),\qquad\mathrm{spec}(K)\subseteq[0,\tfrac7{12}]\cup\{1\},$$
--   so $1-\sup(\mathrm{spec}(K)\setminus\{1\})=5/12$.
--
--   **(b)** Consequently, for every strongly continuous unitary representation $\pi$ of $SO(3)$ on a Hilbert space of any dimension, $T_\pi=\tfrac13(\Pi_x+\Pi_y+\Pi_z)$ satisfies $\mathrm{spec}(T_\pi)\subseteq[0,\tfrac7{12}]\cup\{1\}$. Here $\Pi_a$ is the projection onto the vectors invariant under rotations about the $a$-th axis.
--
--   Differences from the source:
--   - reading: the transition operator of the Kac walk on S² has spectral gap 5/12 → 1 ∈ spec K, 7/12 ∈ spec K and spec K ⊆ [0, 7/12] ∪ {1}; reason: spectral gap = 1 − sup(spec ∖ {1}); the eigenvalue 7/12 is attained at spin j = 4 (proof, p. 9), and 1 on the constants
--   - encoding: the Kac walk transition operator on L²(S²) (rotation about a uniformly random coordinate axis by a uniform angle, ρ = 1/(2π)) → any bounded K on L²(ℝ³, σ) with (K f)(x) = (1/3) Σ_a (1/2π) ∫₀^{2π} f(R_a(θ)x) dθ for σ-a.e. x, σ = volume.toSphere pushed to ℝ³; reason: σ is the surface measure (total mass 3·vol(B³) = 4π); the formula determines K, which is the average of the unitary rotation operators
--   - reading: for any representation π → for every strongly continuous unitary representation π : SO(3) → U(H) on any complex Hilbert space H; reason: the setting stated in the preceding paragraph (p. 8)
--   - encoding: Π_x, Π_y, Π_z: projections onto the vectors invariant under rotations about the coordinate axes → orthogonal projection onto {v : π(g)v = v for all g ∈ SO(3) with g e_a = e_a}; reason: the rotations about an axis are exactly the elements of SO(3) fixing the axis vector
--   - encoding: spec(S) ⊆ [0, 7/12] ∪ {1} → spectrum ℂ S ⊆ ofReal''[0, 7/12] ∪ {1} (gapSet); reason: the complex spectrum of the bounded operator; S is self-adjoint, so this is the same condition
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Theorem 4.1, p. 8

import Definitions.hex_c1.hex_6a.Def_GaussConstCopies_KacWalk

universe u

namespace GaussConstCopies

/-- **Theorem 4.1** (arXiv:2610.06794v2, Theorem 4.1, p. 8; [8, Thm. 1.3, N = 3, ρ = 1/(2π)]).
(a) The transition operator `K` of the Kac walk on `S²` has spectral gap `5/12`: `1 ∈ spec(K)`,
`7/12 ∈ spec(K)` and `spec(K) ⊆ [0, 7/12] ∪ {1}` (so `1 − sup(spec(K) ∖ {1}) = 5/12`).
(b) As a consequence, for every strongly continuous unitary representation `π` of `SO(3)` on a
Hilbert space `H` (any dimension), `spec(T_π) ⊆ [0, 7/12] ∪ {1}`, where
`T_π = (Π_x + Π_y + Π_z)/3` (Eq. (4.1)). -/
theorem theorem_4_1 :
    (∀ K : L2S2 →L[ℂ] L2S2, IsKacOperator K →
      (1 : ℂ) ∈ spectrum ℂ K ∧ (((7 / 12 : ℝ)) : ℂ) ∈ spectrum ℂ K ∧
        spectrum ℂ K ⊆ gapSet (7 / 12)) ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (π : SO3 →* (H →L[ℂ] H)), IsSO3Rep π → spectrum ℂ (Tpi π) ⊆ gapSet (7 / 12) := by sorry

end GaussConstCopies
