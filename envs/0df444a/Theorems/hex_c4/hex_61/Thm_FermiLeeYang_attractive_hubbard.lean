-- Prove2me | Theorems.hex_c4.hex_61.Thm_FermiLeeYang_attractive_hubbard
-- name    : FermiLeeYang.attractive_hubbard
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:34:50.00305+00:00
-- url     : https://prove2.me/theorems/c4615ef4-dc13-531d-9ac3-03ede8d4c096
-- title:
--   Section 1.2, Eqs. (6)–(9) — attractive Hubbard model with time-reversal-invariant hopping is fermionic Lee-Yang after the pseudospin rotation; zeros in the pairing field are imaginary
-- statement:
--   Let $S$ be a finite set of sites, $t$ a Hermitian time-reversal-invariant hopping matrix on spinful modes ($J^TtJ=t^*$, $J=I\otimes i\sigma^y$; this contains Eq. (6) with $t_{ij,\uparrow}=t^*_{ij,\downarrow}$), $U_i\in\mathbb R$, and $H=\sum_{i\sigma,j\sigma'}t_{i\sigma,j\sigma'}a^\dagger_{i\sigma}a_{j\sigma'}-\sum_i|U_i|(n_{i\uparrow}-\tfrac12)(n_{i\downarrow}-\tfrac12)$, $P=\sum_i(a^\dagger_{i\uparrow}a^\dagger_{i\downarrow}+a_{i\downarrow}a_{i\uparrow})$. For every Jordan–Wigner ordering: (Eq. (8)) with $b_{i1}=(a_{i\uparrow}+a^\dagger_{i\downarrow})/\sqrt2$, $b_{i2}=(a^\dagger_{i\uparrow}-a_{i\downarrow})/\sqrt2$, $b^\dagger_{i1}b_{i1}+b^\dagger_{i2}b_{i2}=a^\dagger_{i\uparrow}a^\dagger_{i\downarrow}+a_{i\downarrow}a_{i\uparrow}+1$ for every site $i$; (membership) the pseudospin rotation (7) is implemented by a unitary $\mathcal U$ ($\mathcal Ua_{i\uparrow}\mathcal U^\dagger=b_{i1}$, $\mathcal Ua_{i\downarrow}\mathcal U^\dagger=b_{i2}$) for which $\mathcal U^\dagger H\mathcal U$ is a Definition-1 Hamiltonian with $A=0$ plus a real constant and $\mathcal U^\dagger P\mathcal U=\sum_{i,\sigma}n_{i\sigma}$ plus a real constant; (zeros) for every $\beta>0$ every complex zero $h$ of $\mathrm{Tr}\exp(-\beta(H+hP))$ has $\mathrm{Re}\,h=0$.
--
--   Differences from the source:
--   - reading: the family 'lies in the fermionic Lee-Yang class' after the mode transformation → there is a unitary 𝒰 with 𝒰 a_x 𝒰† = b_x (the paper's transformed modes) such that 𝒰†H𝒰 is a Definition-1 Hamiltonian with A = 0 plus a real constant and 𝒰†(field)𝒰 = Σ n_i plus a real constant; reason: p. 3: the class is taken 'up to unitary equivalence' and Theorem 2 applies to U†HU with the field rotated; additive constants do not move the zeros (the paper's Eq. (3), (8) carry such constants)
--   - reading: Eq. (6) with t_{ij,↑} = t*_{ij,↓}, generalized on p. 4 to the time-reversal-invariant hopping (9) → one statement for every Hermitian t with Jᵀ t J = t*; Eq. (6) is the case t_{iσ,jσ'} = δ_{σσ'} t_{ij,σ}; reason: the paper's own generalization (9), which contains (6); hopping matrices of Hamiltonians are Hermitian
--   - encoding: |U_i|, arbitrary strengths → U : S → ℝ with |U i| in the Hamiltonian; reason: same set of Hamiltonians
--   - encoding: inverse temperature β, never stated → β : ℝ with 0 < β, every such β; reason: the paper uses β only as an inverse temperature with ϵ = β/M > 0 (p. 9); every positive β is covered
--   - encoding: fermion modes with canonical anticommutation relations on the Fock space → the published Jordan–Wigner operators GaussTesting.annihilator on Fin N → Fin 2 (1 = occupied); labelled modes through an arbitrary ordering e : ι ≃ Fin N, quantified over every ordering; reason: any ordering gives a unitarily equivalent CAR representation; the statement holds for each one
-- source:
--   Rayudu, Misawa, Zhao, Takahashi, Lee-Yang theorem for fermions, arXiv:2609.23942v2, Section 1.2, Attractive Hubbard model in a pairing field (Eqs. (6)–(9)), p. 3

import Definitions.hex_03.hex_49.Def_FermiLeeYang_Models
set_option autoImplicit false

noncomputable section

open Matrix
open scoped ComplexOrder

namespace FermiLeeYang

/-- **Section 1.2, attractive Hubbard model in a pairing field** (Eqs. (6)–(9)). For the spinful
attractive Hubbard model with Hermitian, time-reversal-invariant hopping `t` (`Jᵀ t J = t*`; this
contains Eq. (6) with `t_{ij,↑} = t*_{ij,↓}`) and arbitrary `|U_i|`, and every Jordan–Wigner
ordering `e`: (Eq. (8)) the pseudospin modes (7) satisfy `ñ_{i1} + ñ_{i2} = a†_{i↑}a†_{i↓} +
a_{i↓}a_{i↑} + 1` for every site; (membership) the pseudospin rotation (7) is implemented by a unitary
`𝒰` with `𝒰†H𝒰` a Hamiltonian of Definition 1 with `A = 0` plus a real constant and
`𝒰†(pairing field)𝒰 = Σ n` plus a real constant; (zeros) for every `β > 0` every zero `h` of
`Tr exp(−β(H + h Σ_i (a†_{i↑}a†_{i↓} + a_{i↓}a_{i↑})))` is purely imaginary
(arXiv:2609.23942v2, Section 1.2, Eqs. (6)–(9), pp. 3–4). -/
theorem attractive_hubbard {S : Type*} [Fintype S] [DecidableEq S] {N : ℕ}
    (e : S × Fin 2 ≃ Fin N) (t : Matrix (S × Fin 2) (S × Fin 2) ℂ) (ht : t.IsHermitian)
    (hTR : (timeRevJ S)ᵀ * t * timeRevJ S = t.map star) (U : S → ℝ) :
    (∀ i : S, (pseudospin e (i, 0))ᴴ * pseudospin e (i, 0) + (pseudospin e (i, 1))ᴴ * pseudospin e (i, 1) =
      creAt e (i, 0) * creAt e (i, 1) + annAt e (i, 1) * annAt e (i, 0) + 1) ∧
    (∃ 𝒰 : Op N, Implements e 𝒰 (pseudospin e) ∧
      ∃ d : LYHam N, d.A = 0 ∧ ∃ c c' : ℝ,
        𝒰ᴴ * hubbardAttractive e t U * 𝒰 = d.H + (c : ℂ) • 1 ∧
        𝒰ᴴ * pairField e * 𝒰 = totalNum N + (c' : ℂ) • 1) ∧
    (∀ β : ℝ, 0 < β → ∀ h : ℂ,
      partitionFn β (hubbardAttractive e t U) (pairField e) h = 0 → h.re = 0) := by sorry

end FermiLeeYang
