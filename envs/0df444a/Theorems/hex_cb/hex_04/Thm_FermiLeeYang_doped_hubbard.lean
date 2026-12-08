-- Prove2me | Theorems.hex_cb.hex_04.Thm_FermiLeeYang_doped_hubbard
-- name    : FermiLeeYang.doped_hubbard
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:35:17.997048+00:00
-- url     : https://prove2.me/theorems/cb04162b-16d4-5b14-abd5-ef1b4173b694
-- title:
--   Section 1.2, Eq. (13) — doped bipartite Hubbard model: zeros in $|\mathrm{Re}\,h|\le|\mu|$ and a gap $\ge(h-|\mu|)/8$ for $h>|\mu|$
-- statement:
--   Let $H$ be the bipartite repulsive Hubbard model (10) (finite sites $A\cup B$, arbitrary complex $t_{ij}$, real $U_i$), $\mu\in\mathbb R$, $H_\mu=H-\mu\sum_i(n_{i\uparrow}+n_{i\downarrow})$, and $F$ the staggered Zeeman field (11). (zeros) For every $\beta>0$, every complex zero $h$ of $\mathrm{Tr}\exp(-\beta(H_\mu+hF))$ satisfies $|\mathrm{Re}\,h|\le|\mu|$. (gap) For every real $h>|\mu|$, $H_\mu+hF$ has a nondegenerate ground state and every other eigenvalue is at least $E_0+(h-|\mu|)/8$.
--
--   Differences from the source:
--   - reading: 'a spectral gap of at least (h − |µ|)/8' → HasGroundGap with δ = (h − |µ|)/8: a simple lowest eigenvalue and every other eigenvalue ≥ E₀ + δ; reason: the same gap notion as Theorem 3, from which the paper derives it
--   - encoding: |U_i| and the bipartite graph → as in the repulsive bipartite item: U : S → ℝ, a Boolean label for A, arbitrary complex t; reason: same set of Hamiltonians
--   - encoding: inverse temperature β, never stated → β : ℝ with 0 < β, every such β; reason: the paper uses β only as an inverse temperature with ϵ = β/M > 0 (p. 9); every positive β is covered
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.2, Doped Hubbard model (Eq. (13)), p. 5

import Definitions.hex_03.hex_49.Def_FermiLeeYang_Models
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Section 1.2, doped Hubbard model** (Eq. (13)). For the bipartite repulsive Hubbard model (10)
with the chemical-potential term `−µ Σ_i (n_{i↑} + n_{i↓})`, in the staggered Zeeman field (11):
every zero `h` of the partition function satisfies `|Re h| ≤ |µ|` (every `β > 0`), and for real
`h > |µ|` the Hamiltonian has a nondegenerate ground state with a spectral gap of at least
`(h − |µ|)/8` (arXiv:2609.23942v2, Section 1.2, Eq. (13), p. 5). -/
theorem doped_hubbard {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (e : S × Fin 2 ≃ Fin N) (inA : S → Bool) (t : S → S → ℂ) (U : S → ℝ) (μ : ℝ) :
    (∀ β : ℝ, 0 < β → ∀ h : ℂ,
      partitionFn β (hubbardBipartite e inA t U - (μ : ℂ) • spinfulNum e) (stagZeeman e inA) h = 0 →
        |h.re| ≤ |μ|) ∧
    (∀ h : ℝ, |μ| < h →
      HasGroundGap (hubbardBipartite e inA t U - (μ : ℂ) • spinfulNum e + (h : ℂ) • stagZeeman e inA)
        ((h - |μ|) / 8)) := by sorry

end FermiLeeYang
