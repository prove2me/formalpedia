-- Prove2me | Theorems.hex_78.hex_87.Thm_SchmidtNonAdd_theorem_3
-- name    : SchmidtNonAdd.theorem_3
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:07.571805+00:00
-- url     : https://prove2.me/theorems/788712a4-8912-5dd5-bce4-f1b1bf1b7fc3
-- title:
--   Theorem 3 (corrected: $r_c(\rho_d)=d+1$ iff $d=1$ or $d$ prime) — $\varphi_2\to\rho_d$ by DIO
-- statement:
--   Let $d\ge1$ and $\rho_d=\frac1d\sum_{k<d}|\phi_k\rangle\langle\phi_k|$ on $\mathbb C^{2d}$ (Eqs. (28), (31)).
--
--   (a) There is a DIO map $\Lambda:M_2\to M_{2d}$ with $\Lambda(\varphi_2)=\rho_d$.
--
--   (b) $r_c(\rho_d)=d+1$ if and only if $d=1$ or $d$ is prime; and $r_c(\rho_d)\le d$ when $d$ is composite.
--
--   The source states $r_c(\rho_d)=d+1$ for every $d\in\mathbb N$; (b) corrects this.
--
--   Differences from the source:
--   - correction: 'For any d ∈ N, r_c(ρ_d) = d + 1' → r_c(ρ_d) = d + 1 iff d = 1 or d is prime; r_c(ρ_d) ≤ d for composite d; reason: ρ_d = (1/d)·(projector onto span{ϕ_k}), so any orthonormal basis of the span decomposes it; for d = pq the coset-times-character basis has vectors with p + q ≤ d nonzero coordinates (d = 4: 4 < 5; d = 6: 5 < 7); the lower bound d + 1 for prime d rests on Lemma 1(a)
--   - encoding: d ∈ ℕ (Eq. (28): 'each non-negative integer d') → 1 ≤ d; reason: for d = 0 there are no vectors ϕ_k and ℂ^{2d} = ℂ^0 carries no state
--   - encoding: ℂ^{2d} with basis |0⟩,…,|d−1⟩,|d⟩,…,|2d−1⟩ → index type Fin d ⊕ Fin d (Sum.inl i ↔ |i⟩, Sum.inr j ↔ |d + j⟩); reason: a relabeling of the incoherent basis; coherence rank and DIO are unchanged
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, Theorem 3, p. 5 (PDF p. 5)

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

namespace SchmidtNonAdd

/-- arXiv:1808.10516v1, Theorem 3 (p. 5), corrected: let `d ≥ 1`. (a) Some DIO map
`Λ : M_2 → M_{2d}` sends `φ_2` to `ρ_d`. (b) `r_c(ρ_d) = d + 1` if and only if `d = 1` or `d`
is prime, and `r_c(ρ_d) ≤ d` when `d` is composite. -/
theorem theorem_3 (d : ℕ) (hd : 1 ≤ d) :
    (∃ Λ : QAlgorithms.Superop (Fin 2) (Fin d ⊕ Fin d), IsDIO Λ ∧ Λ (maxCoh 2) = rhoD d) ∧
      (coherenceNumber (rhoD d) = d + 1 ↔ (d = 1 ∨ d.Prime)) ∧
      (¬ (d = 1 ∨ d.Prime) → coherenceNumber (rhoD d) ≤ d) := by sorry

end SchmidtNonAdd
