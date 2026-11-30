-- Prove2me | Theorems.hex_7f.hex_a8.Thm_RamanujanLiftTower136_Tower_norm_characters_constant
-- name    : RamanujanLiftTower136.Tower.norm_characters_constant
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T19:59:39.176226+00:00
-- url     : https://prove2.me/theorems/7fa8c567-3e06-59a0-af5a-ffababd1d98e
-- title:
--   Prop 5.1: norm-character functions are $U_0$-invariant, hence constant
-- statement:
--   This formalizes the group-theoretic part of the argument in the proof of Proposition 5.1 that the one-dimensional (norm-character) constituents of the Brandt module are constant functions.
--
--   **Setting.** In the paper, $G=\hat D^\times$, $N=\mathrm{nrd}$, $H=U_n$, $K=U_0$ and $\Gamma=D^\times$. A norm-character function has the form $g\mapsto\chi(\mathrm{nrd}(g))$.
--
--   **Statement.**
--
--   1. **Equal norm images.** Let $N:G\to A$ be a homomorphism to an abelian group, $\chi:A\to B$ a homomorphism, and $H,K\le G$ subgroups with $N(K)\subseteq N(H)$. If $g\mapsto\chi(N(g))$ is invariant under right multiplication by $H$, then it is invariant under right multiplication by $K$. In the paper, $\mathrm{nrd}(U_n)=\prod_R\mathcal O_{F,R}^\times=\mathrm{nrd}(U_0)$, so a norm-character function invariant under $U_n$ is invariant under $U_0$.
--
--   2. **A single double coset.** Let $\Gamma,K\le G$ and suppose $\Gamma\backslash G/K$ is a single point, i.e. every $g'$ equals $\gamma gk$ for some $\gamma\in\Gamma$ and $k\in K$. Then every function $h$ that is left-$\Gamma$-invariant and right-$K$-invariant is constant. In the paper, $D^\times\backslash\hat D^\times/U_0\simeq\mathrm{Cl}(E_0)$ is a singleton, so the descended norm-character function is constant.
--
--   Together these show that the noncuspidal subspace consists exactly of the constants, without describing the global reduced-norm image.
-- source:
--   Strongly explicit Ramanujan 2-lift towers via Hilbert modular forms (mission paper), Section 5, proof of Proposition 5.1: 'Hence nrd(U_n) = ∏_R O^×_{F,R} = nrd(U_0). A norm-character function invariant under U_n is therefore invariant under U_0. It descends to D^×\D̂^×/U_0 ≃ Cl(E_0), which is a singleton by Proposition 3.3. Thus the noncuspidal subspace consists exactly of constants.'

import Mathlib.Algebra.Group.Subgroup.Map

namespace RamanujanLiftTower136.Tower
theorem norm_characters_constant :
    (∀ {G A B : Type} [Group G] [CommGroup A] [Group B] (N : G →* A) (χ : A →* B)
      (H K : Subgroup G), K.map N ≤ H.map N →
      (∀ g : G, ∀ u ∈ H, χ (N (g * u)) = χ (N g)) →
      ∀ g : G, ∀ u ∈ K, χ (N (g * u)) = χ (N g)) ∧
    (∀ {G X : Type} [Group G] (Γ K : Subgroup G) (h : G → X),
      (∀ γ ∈ Γ, ∀ g, h (γ * g) = h g) → (∀ k ∈ K, ∀ g, h (g * k) = h g) →
      (∀ g g' : G, ∃ γ ∈ Γ, ∃ k ∈ K, g' = γ * g * k) →
      ∀ g g' : G, h g = h g') := by sorry
end RamanujanLiftTower136.Tower
