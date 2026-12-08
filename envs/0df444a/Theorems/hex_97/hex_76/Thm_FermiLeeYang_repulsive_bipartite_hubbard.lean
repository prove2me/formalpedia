-- Prove2me | Theorems.hex_97.hex_76.Thm_FermiLeeYang_repulsive_bipartite_hubbard
-- name    : FermiLeeYang.repulsive_bipartite_hubbard
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:38.862696+00:00
-- url     : https://prove2.me/theorems/9776afbf-95c2-5c7e-bb8c-3453398bb0e9
-- title:
--   Section 1.2, Eqs. (10)–(11) — the repulsive Hubbard model on bipartite graphs is fermionic Lee-Yang; zeros in the staggered Zeeman field are purely imaginary
-- statement:
--   Let $S$ be a finite set of sites split into $A\cup B$, $t_{ij}\in\mathbb C$ arbitrary hoppings across the bipartition, $U_i\in\mathbb R$ arbitrary, and $H=\sum_\sigma\sum_{i\in A,j\in B}(t_{ij}a^\dagger_{i\sigma}a_{j\sigma}+\bar t_{ij}a^\dagger_{j\sigma}a_{i\sigma})+\sum_i|U_i|(n_{i\uparrow}-\tfrac12)(n_{i\downarrow}-\tfrac12)$ (Eq. (10)); let $F=\sum_{i\in A}(n_{i\uparrow}-n_{i\downarrow})-\sum_{i\in B}(n_{i\uparrow}-n_{i\downarrow})$ be the staggered Zeeman field (11). For every Jordan–Wigner ordering of the modes:
--   (membership) the particle-hole transformation $a\mapsto a^\dagger$ on the modes $(i,\downarrow)$, $i\in A$, and $(i,\uparrow)$, $i\in B$, is implemented by a unitary $\mathcal U$ for which $\mathcal U^\dagger H\mathcal U$ is a Definition-1 Hamiltonian with $A=0$ plus a real constant and $\mathcal U^\dagger F\mathcal U=\sum_{i,\sigma}n_{i\sigma}$ plus a real constant;
--   (zeros) for every $\beta>0$, every complex zero $h$ of $\mathrm{Tr}\exp(-\beta(H+hF))$ has $\mathrm{Re}\,h=0$.
--
--   Differences from the source:
--   - reading: the family 'lies in the fermionic Lee-Yang class' after the mode transformation → there is a unitary 𝒰 with 𝒰 a_x 𝒰† = b_x (the paper's transformed modes) such that 𝒰†H𝒰 is a Definition-1 Hamiltonian with A = 0 plus a real constant and 𝒰†(field)𝒰 = Σ n_i plus a real constant; reason: p. 3: the class is taken 'up to unitary equivalence' and Theorem 2 applies to U†HU with the field rotated; additive constants do not move the zeros (the paper's Eq. (3), (8) carry such constants)
--   - reading: 'any bipartite graph' with the vertex partition A ∪ B → any finite site set with a Boolean label for A; the graph is the support of t; reason: every bipartite graph has this form; t vanishes off the edges
--   - encoding: |U_i|, arbitrary strengths → U : S → ℝ with |U i| in the Hamiltonian; reason: same set of Hamiltonians
--   - encoding: inverse temperature β, never stated → β : ℝ with 0 < β, every such β; reason: the paper uses β only as an inverse temperature with ϵ = β/M > 0 (p. 9); every positive β is covered
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.2, Repulsive Hubbard model on bipartite graphs (Eqs. (10)–(11)), p. 4

import Definitions.hex_03.hex_49.Def_FermiLeeYang_Models
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Repulsive Hubbard model on bipartite graphs** (Section 1.2, Eqs. (10)–(11)). For the spinful
repulsive Hubbard model (10) on any finite vertex set split into `A ∪ B`, with arbitrary complex
hoppings `t_ij` across the bipartition and arbitrary `|U_i|`, and every Jordan–Wigner ordering `e` of
the modes: (membership) the unsigned particle-hole transformation on the modes `(i, ↓)`, `i ∈ A`, and
`(i, ↑)`, `i ∈ B`, is implemented by a unitary `𝒰`, and `𝒰†H𝒰` is a Hamiltonian of Definition 1 with
`A = 0` plus a real constant, while `𝒰†(staggered field)𝒰 = Σ_i n_i` plus a real constant;
(zeros) for every `β > 0` every zero `h` of `Tr exp(−β(H + h·[Σ_{i∈A}(n_{i↑} − n_{i↓}) −
Σ_{i∈B}(n_{i↑} − n_{i↓})]))` is purely imaginary (arXiv:2609.23942v2, Section 1.2, Eqs. (10)–(11),
p. 4). -/
theorem repulsive_bipartite_hubbard {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (e : S × Fin 2 ≃ Fin N) (inA : S → Bool) (t : S → S → ℂ) (U : S → ℝ) :
    (∃ 𝒰 : Op N, Implements e 𝒰 (particleHole e (bipartiteFlip inA)) ∧
      ∃ d : LYHam N, d.A = 0 ∧ ∃ c c' : ℝ,
        𝒰ᴴ * hubbardBipartite e inA t U * 𝒰 = d.H + (c : ℂ) • 1 ∧
        𝒰ᴴ * stagZeeman e inA * 𝒰 = totalNum N + (c' : ℂ) • 1) ∧
    (∀ β : ℝ, 0 < β → ∀ h : ℂ,
      partitionFn β (hubbardBipartite e inA t U) (stagZeeman e inA) h = 0 → h.re = 0) := by sorry

end FermiLeeYang
