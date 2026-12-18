-- Prove2me | Theorems.hex_90.hex_f6.Thm_DepolGaussian_lemma_II_2
-- name    : DepolGaussian.lemma_II_2
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T04:46:14.134514+00:00
-- url     : https://prove2.me/theorems/90f65b85-e8cc-5b47-ae28-8eff1f68e699
-- title:
--   Lemma II.2: $p_N=m_{M,N}(ab)^{\lambda_2}q_N$, $=\frac{m_{M,N}}\eta(a^{\lambda_1+1}b^{\lambda_2}-a^{\lambda_2}b^{\lambda_1+1})$ for $\eta>0$, $=m_{M,N}(N+1)/2^M$ for $\eta=0$
-- statement:
--   Let $0\le\eta\le1$, $a=(1+\eta)/2$, $b=(1-\eta)/2$, $N\le M$ with $N\equiv M\pmod2$, $\lambda_1=(M+N)/2$, $\lambda_2=(M-N)/2$, and $p_N=\operatorname{Tr}[\Pi_\lambda\mathcal D_\eta^{\otimes M}(\rho)]$ for a state $\rho$ on $\mathrm{Sym}^M(\mathbb C^2)$. Then
--   $$p_N=m_{M,N}(ab)^{\lambda_2}q_N,\qquad q_N=\sum_{k=0}^Na^{N-k}b^k,\qquad(\text{II.3})$$
--   and $p_N=\frac{m_{M,N}}\eta\big(a^{\lambda_1+1}b^{\lambda_2}-a^{\lambda_2}b^{\lambda_1+1}\big)$ if $\eta>0$, $p_N=m_{M,N}(N+1)/2^M$ if $\eta=0$ (II.4).
--
--   Differences from the source:
--   - encoding: operators on Sym^n(C²) ⊂ (C²)^{⊗n} → matrices in the Dicke basis |D^n_0⟩,…,|D^n_n⟩ (Fin (n+1)), lifted to (C²)^{⊗n} by V X V† (symLift); reason: V : |k⟩ ↦ |D^n_k⟩ is an isometry onto Sym^n(C²); same operators
--   - encoding: Π_λ, the projection onto V²_λ ⊗ S_λ → isoProj M N (total-spin eigenspace projector); reason: the λ-isotypic component is the total-spin-N/2 subspace
--   - reading: p_N, input-independent by Lemma II.1 → the trace evaluated at an arbitrary state ρ, quantified over all states; reason: Lemma II.1 makes the choice irrelevant; the statement holds for each ρ
--   - reading: η not restated → 0 ≤ η ≤ 1; reason: standing range (p. 9)
-- source:
--   arXiv:2609.39747v3, Lemma II.2, p. 12

import Mathlib
import Definitions.hex_bd.hex_55.Def_DepolGaussian_Operators
import Definitions.hex_04.hex_d9.Def_DepolGaussian_Qubits

set_option autoImplicit false

namespace DepolGaussian

/-- Lemma II.2 (arXiv:2609.39747v3, p. 12). Let `η ∈ [0,1]`, `a = (1+η)/2`, `b = (1−η)/2`, `N`
a sector of `M` with `λ₁ = (M+N)/2`, `λ₂ = (M−N)/2`, and `p_N = Tr[Π_λ D_η^{⊗M}(ρ)]` for a state
`ρ` on `Sym^M(ℂ²)` (independent of `ρ` by Lemma II.1). Then
(II.3) `p_N = m_{M,N} (ab)^{λ₂} q_N` with `q_N = ∑_{k=0}^N a^{N−k} b^k`; and (II.4)
`p_N = (m_{M,N}/η)(a^{λ₁+1} b^{λ₂} − a^{λ₂} b^{λ₁+1})` if `η > 0`, `p_N = m_{M,N}(N+1)/2^M` if
`η = 0`. -/
theorem lemma_II_2 (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (M N : ℕ) (hNM : N ≤ M)
    (hpar : N % 2 = M % 2) (ρ : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) (hρ : IsDensity ρ) :
    let a : ℝ := (1 + η) / 2
    let b : ℝ := (1 - η) / 2
    let l1 : ℕ := (M + N) / 2
    let l2 : ℕ := (M - N) / 2
    let p : ℂ := (isoProj M N * mapTpow (depol η) M (symLift M ρ)).trace
    (p = ((multN M N : ℝ) * (a * b) ^ l2 *
        ∑ k ∈ Finset.range (N + 1), a ^ (N - k) * b ^ k : ℝ)) ∧
    (0 < η → p = ((multN M N : ℝ) / η *
        (a ^ (l1 + 1) * b ^ l2 - a ^ l2 * b ^ (l1 + 1)) : ℝ)) ∧
    (η = 0 → p = ((multN M N : ℝ) * (N + 1) / 2 ^ M : ℝ)) := by sorry

end DepolGaussian
