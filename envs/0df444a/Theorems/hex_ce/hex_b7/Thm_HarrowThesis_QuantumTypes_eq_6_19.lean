-- Prove2me | Theorems.hex_ce.hex_b7.Thm_HarrowThesis_QuantumTypes_eq_6_19
-- name    : HarrowThesis.QuantumTypes.eq_6_19
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:56.744837+00:00
-- url     : https://prove2.me/theorems/ceb7d705-bc67-5d7b-935a-b4daa0855172
-- title:
--   Eq. (6.19): $\exp(nH(\bar\lambda))(n+d)^{-d(d+1)/2}\le\operatorname{Tr}\Pi_\lambda\le\exp(nH(\bar\lambda))(n+d)^{d(d-1)/2}$
-- statement:
--   For every $n\ge1$ and $\lambda\in\mathcal I_{d,n}$, the projector $\Pi_\lambda$ onto $\mathcal Q^d_\lambda\otimes\mathcal P_\lambda\subset(\mathbb C^d)^{\otimes n}$ satisfies
--   $$\exp(nH(\bar\lambda))(n+d)^{-d(d+1)/2}\le\operatorname{Tr}\Pi_\lambda\le\exp(nH(\bar\lambda))(n+d)^{d(d-1)/2},$$
--   with $\bar\lambda=\lambda/n$ and $\exp$ base 2.
--
--   Differences from the source:
--   - encoding: n ≥ 1 implicit (t̄ = t/n, λ̄ = λ/n) → hypothesis 0 < n; reason: the normalized type/diagram is undefined at n = 0; excludes only that undefined case
--   - encoding: Tr Π_λ (a real number) → real part of the complex matrix trace; reason: the trace is real (Π_λ and ρ^{⊗n} Hermitian), so the real part is the trace
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (6.19), p. 129

import Mathlib
import Definitions.hex_85.hex_71.Def_HarrowThesis_QuantumTypes_Basic

noncomputable section

open scoped Matrix

namespace HarrowThesis.QuantumTypes

open QAlgorithms.Schur KWSpectrum.Estimator

/-- Harrow, arXiv:quant-ph/0512255v1, Eq. (6.19), p. 129 (§6.2): for every `n ≥ 1` and
`λ ∈ I_{d,n}`, `exp(nH(λ̄)) (n + d)^{−d(d+1)/2} ≤ Tr Π_λ ≤ exp(nH(λ̄)) (n + d)^{d(d−1)/2}`, where
`Π_λ` is the projector onto `Q^d_λ ⊗ P_λ ⊂ (ℂ^d)^{⊗n}`, `λ̄ = λ/n` and `exp` is base 2. -/
theorem eq_6_19 {d n : ℕ} (hn : 0 < n) (lam : Partition d n) :
    (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (youngFrac lam)) / (n + d : ℝ) ^ (d * (d + 1) / 2) ≤
        trProj lam ∧
      trProj lam ≤
        (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (youngFrac lam)) * (n + d : ℝ) ^ (d * (d - 1) / 2) := by sorry

end HarrowThesis.QuantumTypes
