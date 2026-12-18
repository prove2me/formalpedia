-- Prove2me | Theorems.hex_60.hex_0b.Thm_DepolGaussian_lemma_II_1
-- name    : DepolGaussian.lemma_II_1
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:26.237089+00:00
-- url     : https://prove2.me/theorems/600bdc32-89a8-5119-a1ab-70a03d70230f
-- title:
--   Lemma II.1: the sector probability $\operatorname{Tr}[\Pi_\lambda\mathcal D_\eta^{\otimes M}(\rho)]$ does not depend on the state $\rho$ on $\mathrm{Sym}^M(\mathbb C^2)$
-- statement:
--   Let $0\le\eta\le1$, $M\in\mathbb N$ and $N\le M$ with $N\equiv M\pmod 2$ (so $\lambda=((M+N)/2,(M-N)/2)\in\Lambda(M,2)$), and let $\Pi_\lambda$ be the projector onto the isotypic component $V^2_\lambda\otimes S_\lambda$. For any two states $\rho,\sigma$ on $\mathrm{Sym}^M(\mathbb C^2)$,
--   $$\operatorname{Tr}[\Pi_\lambda\mathcal D_\eta^{\otimes M}(\rho)]=\operatorname{Tr}[\Pi_\lambda\mathcal D_\eta^{\otimes M}(\sigma)],$$
--   i.e. $p_N=\operatorname{Tr}[\Pi_\lambda\mathcal D_\eta^{\otimes M}(\rho)]$ is independent of $\rho$.
--
--   Differences from the source:
--   - encoding: operators on Sym^n(C²) ⊂ (C²)^{⊗n} → matrices in the Dicke basis |D^n_0⟩,…,|D^n_n⟩ (Fin (n+1)), lifted to (C²)^{⊗n} by V X V† (symLift); reason: V : |k⟩ ↦ |D^n_k⟩ is an isometry onto Sym^n(C²); same operators
--   - encoding: Π_λ, the projection onto V²_λ ⊗ S_λ → isoProj M N, the orthogonal projector onto the eigenspace of the total-spin Casimir J² for the eigenvalue (N/2)(N/2+1); reason: the λ-isotypic component of (C²)^{⊗M} is the total-spin-N/2 subspace (p. 2: N/2 is the total spin)
--   - reading: η not restated → 0 ≤ η ≤ 1; reason: standing range of the transmissivity (p. 9, Eq. (I.12))
--   - encoding: p_N is independent of ρ → equal traces for any two states ρ, σ; reason: same statement
-- source:
--   arXiv:2609.39747v3, Lemma II.1, p. 11

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

namespace DepolGaussian

/-- Lemma II.1 (arXiv:2609.39747v3, p. 11). For every `η ∈ [0,1]`, every `M` and every sector
`N` (`N ≤ M`, `N ≡ M mod 2`, i.e. `λ = ((M+N)/2, (M−N)/2) ∈ Λ(M,2)`), the probability
`p_N = Tr[Π_λ D_η^{⊗M}(ρ)]` of the isotypic block `Q_{M,N} ⊗ P_{M,N}` is the same for all states
`ρ` on `Sym^M(ℂ²)` (written in the Dicke basis and lifted to `(ℂ²)^{⊗M}` by `symLift`). -/
theorem lemma_II_1 (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (ρ σ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)
    (hρ : IsDensity ρ) (hσ : IsDensity σ) :
    (isoProj M N * mapTpow (depol η) M (symLift M ρ)).trace =
      (isoProj M N * mapTpow (depol η) M (symLift M σ)).trace := by sorry

end DepolGaussian
