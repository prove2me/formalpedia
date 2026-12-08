-- Prove2me | Theorems.hex_53.hex_3f.Thm_HaagEntropic_theorem_2_5
-- name    : HaagEntropic.theorem_2_5
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:46.325872+00:00
-- url     : https://prove2.me/theorems/533f32a0-5ce7-503b-93bf-321dabd23baa
-- title:
--   Theorem 2.5 — improved Lieb–Schultz–Mattis constraint
-- statement:
--   Let $G$ be a compact Lie group and $U$ a projective unitary representation of $G$ on $\mathbb C^d$ with a class in $H^2(G,U(1))$, and $\beta(g)=\bigotimes_{x\in\mathbb Z}\mathrm{Ad}(U_x(g))$ the on-site action on $A_{\mathbb Z}$. For a pure state $\omega$ on $A_{\mathbb Z}$ the following conditions cannot hold simultaneously:
--   1. the symmetry $G\times\mathbb Z$ is anomalous, $[U]\neq0$ in $H^2(G,U(1))$;
--   2. $\omega$ is translation invariant and symmetric under $\beta$;
--   3. $\omega$ has vanishing entropy density, $s=0$;
--   4. $\omega$ satisfies the clustering condition (21).
--
--   Differences from the source:
--   - reading: class of U in the (differentiable) group cohomology H²(G, U(1)) [70] → U Borel measurable with cocycle c, anomaly = c is not the coboundary of a Borel map b : G → U(1) (Moore's Borel cohomology); reason: for Lie groups the locally smooth (differentiable) and Borel H² coincide; a globally continuous-cochain reading would miss e.g. the spin-1/2 class of SO(3), which has no continuous cocycle
--   - generalization: local dimension d ≥ 2 (opening of Section 2, p. 4) → any d; reason: for d = 1 the algebra is ℂ and the statement holds trivially, for d = 0 there is no state; specializes to d ≥ 2
--   - encoding: states on the quasi-local C*-algebra ⊗_Λ M_d(ℂ) and its GNS representation → compatible families of states on the local matrix algebras A_S (S finite) and compatible unital *-representations; M_X = bicommutant of ⋃_{S ⊆ X finite} π(A_S); reason: a state / representation of the norm closure is determined by, and determines, such a compatible family; bicommutants ignore norm closure
--   - encoding: S(X)_ω := S(M_X)_Ω for a finite region X → von Neumann entropy (natural log) of the density matrix of ω restricted to A_X; reason: π restricted to the simple algebra A_X is a faithful representation onto M_X and ω_X = ⟨Ω, π(·) Ω⟩; same value
--   - encoding: projective unitary representation U of G → a Borel map U : G → U(d) with U(g)U(h) = c(g,h)U(gh); reason: every continuous homomorphism G → PU(d) has a Borel lift, and the induced map to PU(d) of a Borel lift is automatically continuous; [U] depends only on the projective representation
--   - encoding: clustering condition (21), a supremum over a ∈ A_L, b ∈ A_R → ∀ ε > 0 ∃ J ∀ j ≥ J, the bound ≤ ε for all local a ∈ A_S (S ⊆ L finite), b ∈ A_T (T ⊆ R finite), operator norms ≤ 1; reason: local elements are norm dense and the expression is norm continuous; sup → 0 is the ε–J statement
--   - encoding: s = 0 → S_n / n → 0; reason: the limit s exists [64]
-- source:
--   arXiv:2609.13550v2, Theorem 2.5, p. 9 (PDF page 9)

import Mathlib
import Definitions.hex_18.hex_c8.Def_HaagEntropic_Spin
import Definitions.hex_7e.hex_9c.Def_HaagEntropic_Chain

/-!
Theorem 2.5 of Liu and van Luijk, arXiv:2609.13550v2, p. 9 (improved Lieb-Schultz-Mattis
constraint).
-/

namespace HaagEntropic

open scoped Manifold

/-- Theorem 2.5 (p. 9). Let `G` be a compact Lie group, `U` a projective unitary representation of
`G` on `ℂ^d` with cocycle `c`, `β` the induced on-site action on `A_ℤ`. For a pure state `ω` on
`A_ℤ` the following cannot hold simultaneously:
1. the symmetry `G × ℤ` is anomalous (`[c] ≠ 0` in `H²(G, U(1))`);
2. `ω` is translation invariant and symmetric under the on-site action `β`;
3. `ω` has vanishing entropy density, `s = 0`;
4. `ω` satisfies the clustering condition (21). -/
theorem theorem_2_5 {n d : ℕ} {G : Type*} [Group G] [TopologicalSpace G]
    [CompactSpace G] [ChartedSpace (EuclideanSpace ℝ (Fin n)) G]
    [LieGroup 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ((⊤ : ℕ∞) : WithTop ℕ∞) G] [MeasurableSpace G] [BorelSpace G]
    (U : G → Matrix (Fin d) (Fin d) ℂ) (c : G → G → ℂ) (hU : IsProjRep U c)
    (ω : QLState ℤ d) (hpure : ω.IsPure) :
    ¬ (IsAnomalous c ∧ (IsTranslationInvariant ω ∧ IsOnsiteSymmetric U ω) ∧
        ZeroEntropyDensity ω ∧ IsClustering ω) := by sorry

end HaagEntropic
