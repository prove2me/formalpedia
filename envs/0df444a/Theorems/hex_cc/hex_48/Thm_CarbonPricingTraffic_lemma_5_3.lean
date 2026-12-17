-- Prove2me | Theorems.hex_cc.hex_48.Thm_CarbonPricingTraffic_lemma_5_3
-- name    : CarbonPricingTraffic.lemma_5_3
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-12-17T18:44:00.162817+00:00
-- url     : https://prove2.me/theorems/cc48f65f-072f-5796-a26c-2bdd3a000af8
-- title:
--   Lemma 5.3 — the edge-state polyhedron $P(\mathcal S)$ consists of equilibria and contains every equilibrium
-- statement:
--   Let $G=(V,E)$ be a Section 5 network (single externality class, separable, piecewise affine, continuous and strictly increasing travel times, constant edge externalities $g_e\ge0$), and let $\mathcal S=(S,\ell)$ be an edge state with edge-state polyhedron $P(\mathcal S)\subseteq F\times\mathbb R^{I\times V}\times\mathbb R_{\ge0}$.
--
--   **Lemma 5.3.** For every edge state $\mathcal S=(S,\ell)$ the following hold.
--
--   1. $P(\mathcal S)$ is a convex polyhedron.
--   2. Every triple $(x,\pi,\lambda)\in P(\mathcal S)$ consists of a Wardrop equilibrium $x\in WE(\lambda)$, an optimal potential $\pi$ (in the sense of Lemma 5.1), and the price $\lambda$.
--   3. Let $\lambda\ge0$, let $x\in WE(\lambda)$, and let $\varphi(\lambda)$ be the corresponding shortest-path potential. Then
--   $$
--   (x,\varphi(\lambda),\lambda)\in P\bigl(S(\lambda),\ell(\lambda)\bigr),
--   $$
--   where $S(\lambda)$ is the active support and $\ell(\lambda)$ the vector of active function parts of $x$.
--
--   Together with Lemma 5.4, the lemma shows that the equilibrium varies affinely with the price inside each region $\Lambda(\mathcal S)$. This is the structural basis of the equilibrium curve of Theorem 5.1 and the binary search of Theorem 5.2.
--
--   **Formalization Note.** Statement 1 is formalized as $P(\mathcal S)$ being the solution set of finitely many linear inequalities $A_kz\le b_k$ on $\mathbb R^{\text{paths}}\times\mathbb R^{I\times V}\times\mathbb R$. In statement 2, optimality of $\pi$ is spelled out by the two conditions of Lemma 5.1. In statement 3, $\varphi_{i,v}(\lambda)$ is the shortest-path distance `dist` at every node $v$ reachable from $s_i$; the paper notes that its value elsewhere does not matter, so it is left free there.
-- source:
--   Griesbach, Harks, Klimm, Markl, Warode, Carbon Pricing in Traffic Networks, arXiv:2508.09280v2, p. 29, Lemma 5.3

import Mathlib
import Definitions.hex_6b.hex_16.Def_CarbonPricingTraffic_EdgeStatePoly

namespace CarbonPricingTraffic

/-- **Lemma 5.3** (Griesbach, Harks, Klimm, Markl and Warode, Carbon Pricing in Traffic Networks,
arXiv:2508.09280v2, Lemma 5.3, p. 29). For every edge state `S = (S, ℓ)`:
1. `P(S)` is a convex polyhedron (a finite intersection of closed half-spaces);
2. every `(x, π, λ) ∈ P(S)` consists of a Wardrop equilibrium `x ∈ WE(λ)` and an optimal
   potential `π` (in the sense of Lemma 5.1);
3. for `λ ≥ 0` and `x ∈ WE(λ)`, `(x, ϕ(λ), λ) ∈ P(S(λ), ℓ(λ))`, where `ϕ(λ)` are the
   shortest-path potentials (`dist` at nodes reachable from `s_i`; arbitrary elsewhere). -/
theorem lemma_5_3 (N : PANetwork) (hN : N.WellFormed) (S : Finset (Fin N.nI × Fin N.nE))
    (ℓ : Fin N.nE → Fin (N.K + 1)) :
    (∃ (ι : Type) (_ : Fintype ι)
        (A : ι → (N.PFlow × (Fin N.nI → Fin N.nV → ℝ) × ℝ) →ₗ[ℝ] ℝ) (b : ι → ℝ),
        N.statePoly hN S ℓ = {z | ∀ k, A k z ≤ b k}) ∧
    (∀ x π t, (x, π, t) ∈ N.statePoly hN S ℓ →
        x ∈ N.WEq hN t ∧ ∀ i e,
          (0 < N.ceFlow x (i, e) → N.edgeCost e t (N.load x e) = π i (N.head e) - π i (N.tail e)) ∧
          (N.ceFlow x (i, e) = 0 → π i (N.head e) - π i (N.tail e) ≤ N.edgeCost e t (N.load x e))) ∧
    (∀ t, 0 ≤ t → ∀ x ∈ N.WEq hN t, ∃ π : Fin N.nI → Fin N.nV → ℝ,
        (∀ i v, Nonempty (N.SPathBetween (N.src i) v) → π i v = N.dist x t i v) ∧
        (x, π, t) ∈ N.statePoly hN (N.activeSupport x t) (N.activeParts x)) := by sorry

end CarbonPricingTraffic
