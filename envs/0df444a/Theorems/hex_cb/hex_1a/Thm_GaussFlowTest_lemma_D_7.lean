-- Prove2me | Theorems.hex_cb.hex_1a.Thm_GaussFlowTest_lemma_D_7
-- name    : GaussFlowTest.lemma_D_7
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:25:50.503786+00:00
-- url     : https://prove2.me/theorems/cb1a9d7c-c5d1-5e5b-ad4e-4a15a83b7bc5
-- title:
--   Lemma D.7 — $\operatorname{spec}((P_1+P_2+P_3)/3)\subseteq\{1\}\cup[0,7/12]$ for SO(3) rotations about orthogonal axes; zonal states with $\langle z_u,z_v\rangle=P_\ell(u\cdot v)$
-- statement:
--   (i) Let $\rho$ be a continuous unitary representation of $SO(3)$ on a Hilbert space that is an orthogonal (Hilbert) direct sum of finite-dimensional invariant subspaces (this includes every finite-dimensional representation). For orthonormal $u_1,u_2,u_3\in\mathbb R^3$ let $P_j$ project onto the vectors unchanged by every rotation about $u_j$. Then $\operatorname{spec}((P_1+P_2+P_3)/3)\subseteq\{1\}\cup[0,7/12]$ (D.78).
--
--   (ii) In a spin-$\ell$ representation (an irreducible continuous unitary representation of dimension $2\ell+1$, $\ell\ge0$ an integer), for every unit axis $u$ the vectors unchanged by the rotations about $u$ form a line, spanned by a unit vector $z_u$, and the phases can be chosen so that $\langle z_u,z_v\rangle=P_\ell(u\cdot v)$ for all unit $u,v$ (D.79)-(D.80), $P_\ell$ the Legendre polynomial (Rodrigues' formula (D.87)) with $P_\ell(1)=1$.
--
--   Differences from the source:
--   - encoding: states with zero angular momentum along $u$, which are the states unchanged by rotations about $u$ → the fixed space of the rotations about $u$ (`rotAbout u`), of dimension one, spanned by $z_u$; reason: the source identifies the two; the zero-eigenspace of $L_u$ is the fixed space of $e^{-i\varphi L_u}$
--   - encoding: orthogonal direct sum of finite-dimensional spaces → `IsFinDimDirectSum`: an orthogonal family of finite-dimensional invariant subspaces with dense span; reason: the definition of a Hilbert direct sum
-- source:
--   arXiv:2609.40270v1, Lemma D.7, p. 33

import Definitions.hex_bf.hex_e5.Def_GaussFlowTest_Rep
import Definitions.hex_e3.hex_c6.Def_GaussFlowTest_Basic

namespace GaussFlowTest

open GaussTesting Asymptotics
/-- **Lemma D.7** (spectral bound for orthogonal rotation axes), arXiv:2609.40270v1, p. 33.
(i) For a continuous unitary representation of SO(3) on a Hilbert space that is an orthogonal direct
sum of finite-dimensional invariant subspaces (in particular any finite-dimensional one), and
orthonormal axes `u₁, u₂, u₃`, with `P_j` the projector onto the vectors unchanged by every rotation
about `u_j`: `spec((P₁ + P₂ + P₃)/3) ⊆ {1} ∪ [0, 7/12]` (D.78).
(ii) In a spin-`ℓ` representation (irreducible, dimension `2ℓ + 1`), the vectors unchanged by the
rotations about each unit axis `u` form a line, spanned by a unit `z_u`, and the phases can be chosen
so that `⟨z_u, z_v⟩ = P_ℓ(u · v)` (D.79)-(D.80), `P_ℓ` the Legendre polynomial with `P_ℓ(1) = 1`. -/
theorem lemma_D_7 :
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (ρ : SO3 →* (E →L[ℂ] E)), IsContUnitaryRep ρ → IsFinDimDirectSum ρ →
      ∀ u : Fin 3 → Fin 3 → ℝ, (∀ i j, u i ⬝ᵥ u j = if i = j then 1 else 0) →
        SpecGap ((1 / 3 : ℂ) • ∑ j, projOnto (fixedSpace ρ (rotAbout (u j)))) (7 / 12)) ∧
    (∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      [FiniteDimensional ℂ E] (ρ : SO3 →* (E →L[ℂ] E)) (l : ℕ),
      IsContUnitaryRep ρ → IsIrreducibleRep ρ → Module.finrank ℂ E = 2 * l + 1 →
      (∀ u : Fin 3 → ℝ, u ⬝ᵥ u = 1 →
        Module.finrank ℂ (fixedSpace ρ (rotAbout u) : Submodule ℂ E) = 1) ∧
      ∃ z : (Fin 3 → ℝ) → E, ∀ u v : Fin 3 → ℝ, u ⬝ᵥ u = 1 → v ⬝ᵥ v = 1 →
        ‖z u‖ = 1 ∧ z u ∈ fixedSpace ρ (rotAbout u) ∧
          inner ℂ (z u) (z v) = (((legendre l).eval (u ⬝ᵥ v) : ℝ) : ℂ)) := by sorry

end GaussFlowTest
