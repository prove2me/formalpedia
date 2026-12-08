-- Prove2me | Theorems.hex_76.hex_12.Thm_FermiLeeYang_spinless_bipartite_hubbard
-- name    : FermiLeeYang.spinless_bipartite_hubbard
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:50.182469+00:00
-- url     : https://prove2.me/theorems/76120ae7-cb48-5bbb-a562-1d890a733f4e
-- title:
--   Section 1.2, Eq. (12) — spinless repulsive bipartite Hubbard models (incl. interacting Hofstadter) are fermionic Lee-Yang; zeros in the staggered field are imaginary
-- statement:
--   Let $S$ be a finite set of sites split into $A\cup B$, $t_{ij}\in\mathbb C$ and $U_{ij}\in\mathbb R$ arbitrary, $H=\sum_{i\in A,j\in B}(t_{ij}a_i^\dagger a_j+\bar t_{ij}a_j^\dagger a_i)+\sum_{i\in A,j\in B}|U_{ij}|(n_i-\tfrac12)(n_j-\tfrac12)$ (Eq. (12)) and $F=\sum_i\eta_in_i$ with $\eta_i=1$ on $A$ and $-1$ on $B$. The interacting Hofstadter model is the case $t_{ij}=-e^{i\theta_{ij}}$. For every Jordan–Wigner ordering: (membership) the particle-hole transformation on sublattice $B$ is implemented by a unitary $\mathcal U$ for which $\mathcal U^\dagger H\mathcal U$ is a Definition-1 Hamiltonian with $A=0$ plus a real constant and $\mathcal U^\dagger F\mathcal U=\sum_in_i$ plus a real constant; (zeros) for every $\beta>0$ every complex zero $h$ of $\mathrm{Tr}\exp(-\beta(H+hF))$ has $\mathrm{Re}\,h=0$.
--
--   Differences from the source:
--   - reading: the family 'lies in the fermionic Lee-Yang class' after the mode transformation → there is a unitary 𝒰 with 𝒰 a_x 𝒰† = b_x (the paper's transformed modes) such that 𝒰†H𝒰 is a Definition-1 Hamiltonian with A = 0 plus a real constant and 𝒰†(field)𝒰 = Σ n_i plus a real constant; reason: p. 3: the class is taken 'up to unitary equivalence' and Theorem 2 applies to U†HU with the field rotated; additive constants do not move the zeros (the paper's Eq. (3), (8) carry such constants)
--   - reading: bipartite A ∪ B, and the Hofstadter model t_ij = −e^{iθ_ij} (p. 9) → any finite site set with a Boolean label for A and arbitrary complex t; Hofstadter is an instance; reason: every bipartite graph and every choice of phases (no flux condition is needed) is covered
--   - encoding: |U_ij|, arbitrary strengths → U : S → S → ℝ with |U i j| in the Hamiltonian; reason: same set of Hamiltonians
--   - encoding: inverse temperature β, never stated → β : ℝ with 0 < β, every such β; reason: the paper uses β only as an inverse temperature with ϵ = β/M > 0 (p. 9); every positive β is covered
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.2, Spinless repulsive bipartite Hubbard model and interacting Hofstadter model (Eq. (12)), p. 4

import Definitions.hex_03.hex_49.Def_FermiLeeYang_Models
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Section 1.2, spinless repulsive bipartite Hubbard model and interacting Hofstadter model**
(Eq. (12)). For the spinless model (12) on any finite vertex set split into `A ∪ B`, with arbitrary
complex `t_ij` (the interacting Hofstadter model is `t_ij = −e^{iθ_ij}`) and arbitrary `|U_ij|`, and
every Jordan–Wigner ordering `e`: (membership) the particle-hole transformation on sublattice `B` is
implemented by a unitary `𝒰` with `𝒰†H𝒰` a Hamiltonian of Definition 1 with `A = 0` plus a real
constant and `𝒰†(Σ_i η_i n_i)𝒰 = Σ_i n_i` plus a real constant; (zeros) for every `β > 0` every zero
`h` of `Tr exp(−β(H + h Σ_i η_i n_i))` is purely imaginary (arXiv:2609.23942v2, Section 1.2, Eq. (12),
p. 4; Hofstadter model p. 9). -/
theorem spinless_bipartite_hubbard {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (e : S ≃ Fin N) (inA : S → Bool) (t : S → S → ℂ) (U : S → S → ℝ) :
    (∃ 𝒰 : Op N, Implements e 𝒰 (particleHole e (fun i => !inA i)) ∧
      ∃ d : LYHam N, d.A = 0 ∧ ∃ c c' : ℝ,
        𝒰ᴴ * hubbardSpinless e inA t U * 𝒰 = d.H + (c : ℂ) • 1 ∧
        𝒰ᴴ * stagField e inA * 𝒰 = totalNum N + (c' : ℂ) • 1) ∧
    (∀ β : ℝ, 0 < β → ∀ h : ℂ,
      partitionFn β (hubbardSpinless e inA t U) (stagField e inA) h = 0 → h.re = 0) := by sorry

end FermiLeeYang
