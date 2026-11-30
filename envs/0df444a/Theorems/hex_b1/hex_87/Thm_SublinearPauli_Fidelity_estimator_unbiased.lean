-- Prove2me | Theorems.hex_b1.hex_87.Thm_SublinearPauli_Fidelity_estimator_unbiased
-- name    : SublinearPauli.Fidelity.estimator_unbiased
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T21:06:54.150396+00:00
-- url     : https://prove2.me/theorems/b1878515-941d-545d-9e50-fe4d0b5da651
-- title:
--   Protocol P1 is unbiased
-- statement:
--   Let $\rho,\sigma$ be Hermitian $2^N\times 2^N$ matrices. With the shadow overlap statistic
--   $$s_\rho(B,x)=\frac1{\sqrt d}\sum_{S\subseteq[N]}\frac{\hat\rho(B^S)\chi_S(x)}{3^{N-|S|}}$$
--   of Protocol P1 and the Born weights $\Pr[x\mid B]=\operatorname{Re}\operatorname{Tr}(\sigma M_x^B)$,
--
--   $$\sum_{B\in\{X,Y,Z\}^N}\ \sum_{x\in\{-1,1\}^N}\Pr[x\mid B]\,s_\rho(B,x)=\operatorname{Tr}(\rho\sigma).$$
--
--   Equivalently, with $B$ uniform on the $3^N$ bases, $\mathbb E[\tilde F(\rho,\sigma)]=3^N\,\mathbb E_B\mathbb E_\sigma[s_\rho(B,X_B)]=\langle\rho,\sigma\rangle$: the estimator of P1 is unbiased. The factor $3^{-(N-|S|)}$ compensates for the $3^{N-w(Q)}$ bases that measure a Pauli word $Q$ of weight $w(Q)$.
-- source:
--   Dharmavarapu, Acharya, Yu, Liu, Sublinear Copies Suffice for Fidelity Estimation with Pauli Measurements, STOC 2027 submission #230, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/230.pdf, proof of Theorem 1, p.11 (first display)

import Mathlib
import Definitions.hex_d6.hex_fd.Def_SublinearPauli_Fidelity_Protocol

open ClassicalShadow.Linear

namespace SublinearPauli.Fidelity

/-- Unbiasedness of P1 (proof of Theorem 1, p.11): for Hermitian `ρ, σ`,
`Σ_B Σ_x Tr[σ M_x^B] s_ρ(B, x) = Tr[ρσ]`, i.e. `E[F̃] = 3^N E_{B}[E_σ[s_ρ]] = Tr[ρσ]`. -/
theorem estimator_unbiased {N : ℕ} (ρ σ : Op N) (hρ : ρ.IsHermitian) (hσ : σ.IsHermitian) :
    ∑ B : PauliBasis N, ∑ x : PSDPolyApprox.Cube N, bornProb σ B x * overlapStat ρ B x =
      (ρ * σ).trace.re := by sorry

end SublinearPauli.Fidelity
