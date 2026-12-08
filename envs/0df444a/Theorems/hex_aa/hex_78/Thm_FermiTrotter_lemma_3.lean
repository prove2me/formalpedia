-- Prove2me | Theorems.hex_aa.hex_78.Thm_FermiTrotter_lemma_3
-- name    : FermiTrotter.lemma_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:38:56.578617+00:00
-- url     : https://prove2.me/theorems/aa785a83-0b6a-599a-8d28-a2848fd893dc
-- title:
--   Lemma 3 — Hölder-type inequality for the expectation
-- statement:
--   Let $0\le\eta,\xi\le n$ and let $\{B_j\}$, $\{C_j\}$ be finite families of operators on the Fock space with the same index set. Assume every $B_j$ maps the η-electron subspace into the ξ-electron subspace and every $C_j$ is number-preserving. Then
--   $$\max_{|\psi_\eta\rangle}\langle\psi_\eta|\textstyle\sum_jB_j^\dagger C_j^\dagger C_jB_j|\psi_\eta\rangle\le\max_{|\psi_\eta\rangle}\langle\psi_\eta|\sum_jB_j^\dagger B_j|\psi_\eta\rangle\cdot\max_{k,|\varphi_\xi\rangle}\langle\varphi_\xi|C_k^\dagger C_k|\varphi_\xi\rangle$$
--   (Eq. (54)) and $\|\sum_jB_j^\dagger C_j^\dagger C_jB_j\|_\eta\le\|\sum_jB_j^\dagger B_j\|_\eta\max_k\|C_k^\dagger C_k\|_\xi$ (Eq. (55)).
--
--   Differences from the source:
--   - encoding: max over the η-electron manifold (Eq. (33)) → real supremum ⨆ over the unit vectors of the η-electron subspace; reason: bounded and attained on the compact unit sphere when 0 ≤ η ≤ n, so it is the same maximum
--   - encoding: max_ψ ⟨ψ_η|Y|ψ_η⟩ of positive semidefinite Y → ⨆ of Re⟨ψ_η|Y|ψ_η⟩; reason: the expectation of a positive semidefinite operator is real
--   - encoding: max_k over the finite list → ⨆ k over a finite index type (value 0 for an empty family); reason: for an empty family both sides are 0, so nothing is added or lost
-- source:
--   Su, Huang, Campbell, Nearly tight Trotterization of interacting electrons, arXiv:2012.09194v2, Lemma 3 (p. 17)

import Mathlib
import Definitions.hex_13.hex_b8.Def_RealTsirelson_Fermion
import Definitions.hex_91.hex_87.Def_FermiTrotter_Basic

open scoped Matrix ComplexOrder InnerProductSpace

namespace FermiTrotter

/-- **Lemma 3** (Hölder-type inequality for expectation, p. 17). Let `{B_j}`, `{C_j}` be finite
lists of fermionic operators with the same cardinality, each `B_j` mapping the η-electron
subspace into the ξ-electron subspace and each `C_j` number-preserving (`0 ≤ η, ξ ≤ n`). Then
`max_{|ψ_η⟩} ⟨ψ_η|Σ_j B†_jC†_jC_jB_j|ψ_η⟩ ≤ max_{|ψ_η⟩} ⟨ψ_η|Σ_j B†_jB_j|ψ_η⟩ · max_{k,|φ_ξ⟩} ⟨φ_ξ|C†_kC_k|φ_ξ⟩`
(Eq. (54)) and `‖Σ_j B†_jC†_jC_jB_j‖_η ≤ ‖Σ_j B†_jB_j‖_η · max_k ‖C†_kC_k‖_ξ` (Eq. (55)). -/
theorem lemma_3 (n η ξ : ℕ) (hη : η ≤ n) (hξ : ξ ≤ n) {ι : Type} [Fintype ι]
    (B C : ι → Op n) (hB : ∀ j, ∀ ψ ∈ etaSpace n η, act (B j) ψ ∈ etaSpace n ξ)
    (hC : ∀ j, IsNumberPreserving (C j)) :
    expectMaxRe η (∑ j, (B j)ᴴ * (C j)ᴴ * C j * B j) ≤
        expectMaxRe η (∑ j, (B j)ᴴ * B j) * ⨆ k, expectMaxRe ξ ((C k)ᴴ * C k) ∧
    seminorm η (∑ j, (B j)ᴴ * (C j)ᴴ * C j * B j) ≤
        seminorm η (∑ j, (B j)ᴴ * B j) * ⨆ k, seminorm ξ ((C k)ᴴ * C k) := by sorry

end FermiTrotter
