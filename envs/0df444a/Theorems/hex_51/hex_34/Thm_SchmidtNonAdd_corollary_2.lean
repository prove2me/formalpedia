-- Prove2me | Theorems.hex_51.hex_34.Thm_SchmidtNonAdd_corollary_2
-- name    : SchmidtNonAdd.corollary_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:39.99206+00:00
-- url     : https://prove2.me/theorems/51346438-0a69-5572-9d06-20b0384dc681
-- title:
--   Corollary 2 — MCDC never increases pure-state Schmidt rank but can increase the Schmidt number arbitrarily
-- statement:
--   (i) For every $D$, every MCDC map $\Lambda$ on $\mathbb C^D\otimes\mathbb C^D$ and all unit vectors $\psi,\varphi\in\mathbb C^D\otimes\mathbb C^D$ with $\Lambda(|\psi\rangle\langle\psi|)=|\varphi\rangle\langle\varphi|$: $r_S(\varphi)\le r_S(\psi)$ (Schmidt ranks).
--
--   (ii) For every $N\in\mathbb N$ there are $D$, an MCDC map $\Lambda$ on $\mathbb C^D\otimes\mathbb C^D$ and a density matrix $\sigma$ such that $\Lambda(\sigma)$ is not pure and $r_S(\Lambda(\sigma))\ge r_S(\sigma)+N$.
--
--   MCDC maps are the local-unitary channels $X\mapsto(U\otimes V)X(U\otimes V)^\dagger$ and the maps $\tau\circ E\circ\tau$ with $\tau$ the twirl over diagonal unitaries $U_g\otimes U_g^*$ and $E$ CPTP, commuting with $\hat\Delta$ and fixing every $|ij\rangle\langle ij|$, $i\ne j$.
--
--   Differences from the source:
--   - reading: 'monotonically decreasing' → non-increasing: r_S(φ) ≤ r_S(ψ); reason: the standard meaning of a monotone; local unitaries keep the rank
--   - reading: 'Ê is any CPTP map that commutes with Δ̂ …' for Ê = τ∘E∘τ → the inner map E is CPTP, commutes with Δ̂ and fixes |ij⟩⟨ij| for i ≠ j; reason: read literally the definition is circular; the conditions are on E
--   - reading: MCDC: local unitaries 'along with' maps τ∘E∘τ → IsMCDC = union of the two kinds of maps (not closed under composition); reason: as printed; no composition rule is stated
--   - reading: 'increased by an arbitrarily large amount when acting on mixed states' → for every N some state σ (possibly pure) is mapped to a mixed state with r_S(Λσ) ≥ r_S(σ) + N; reason: the abstract says 'when generating mixed states' and the paper's witness (Theorem 3) has pure input φ_2 and mixed output ρ_d
--   - encoding: τ(X) = ∫_G dg (U_g ⊗ U_g^*) X (U_g ⊗ U_g^*)† → its value: keep ⟨ii|X|kk⟩ and ⟨ij|X|ij⟩, zero the other entries; reason: the Haar average of e^{i(θ_i − θ_j − θ_k + θ_l)} is 1 exactly when {i, l} = {j, k}; the same map
--   - encoding: input φ_2 on ℂ^2 ⊗ ℂ^2 and output ρ̂_d on ℂ^{2d} ⊗ ℂ^{2d} → one space ℂ^D ⊗ ℂ^D with D existential; reason: embed both in D = 2d; Schmidt ranks and numbers are unchanged by the embedding
--   - encoding: minimum over pure-state ensembles {p_i, |ψ_i⟩} of max_i r(ψ_i) (Eqs. (2), (9)) → least k with ρ = Σ_a |v_a⟩⟨v_a| for a finite family of unnormalized vectors v_a, each of rank ≤ k (sInf over ℕ); reason: v_a = √p_a ψ_a; finite ensembles suffice (Carathéodory); the set is nonempty for every state, so the value is the same
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Corollary 2, p. 6 (PDF p. 6)

import Mathlib
import Definitions.hex_97.hex_8d.Def_SchmidtNonAdd_Entanglement

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Corollary 2 (p. 6): (i) the Schmidt rank does not increase under MCDC
transformations of pure states; (ii) for every `N` some MCDC map sends some state `σ` to a mixed
state whose Schmidt number exceeds that of `σ` by at least `N`. -/
theorem corollary_2 :
    (∀ (D : ℕ) (Λ : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D)), IsMCDC Λ →
      ∀ ψ φ : Fin D × Fin D → ℂ, IsUnitVec ψ → IsUnitVec φ → Λ (proj ψ) = proj φ →
        schmidtRank φ ≤ schmidtRank ψ) ∧
    (∀ N : ℕ, ∃ (D : ℕ) (Λ : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D))
        (σ : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ),
      IsMCDC Λ ∧ QAlgorithms.IsDensityMatrix σ ∧ (¬ ∃ v, Λ σ = proj v) ∧
        schmidtNumber (Λ σ) ≥ schmidtNumber σ + N) := by sorry

end SchmidtNonAdd
