-- Prove2me | Theorems.hex_55.hex_6e.Thm_HarrowThesis_QuantumTypes_eq_6_16
-- name    : HarrowThesis.QuantumTypes.eq_6_16
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T13:14:55.834682+00:00
-- url     : https://prove2.me/theorems/556edcc2-2210-5842-be88-54395431f1aa
-- title:
--   Eq. (6.16): $\exp(nH(\bar\lambda))(n+d)^{-d(d+1)/2}\le\dim\mathcal P_\lambda\le\exp(nH(\bar\lambda))$
-- statement:
--   For every $n\ge1$ and $\lambda\in\mathcal I_{d,n}$, with $\bar\lambda=\lambda/n$, $H$ the Shannon entropy and $\exp$ base 2,
--   $$\exp(nH(\bar\lambda))(n+d)^{-d(d+1)/2}\le\dim\mathcal P_\lambda\le\exp(nH(\bar\lambda)).$$
--
--   Differences from the source:
--   - encoding: n ≥ 1 implicit (t̄ = t/n, λ̄ = λ/n) → hypothesis 0 < n; reason: the normalized type/diagram is undefined at n = 0; excludes only that undefined case
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, Eq. (6.16), p. 128

import Mathlib
import Definitions.hex_85.hex_71.Def_HarrowThesis_QuantumTypes_Basic

noncomputable section

open scoped Matrix

namespace HarrowThesis.QuantumTypes

open QAlgorithms.Schur KWSpectrum.Estimator

/-- Harrow, arXiv:quant-ph/0512255v1, Eq. (6.16), p. 128 (§6.2): for every `n ≥ 1` and
`λ ∈ I_{d,n}`, `exp(nH(λ̄)) (n + d)^{−d(d+1)/2} ≤ dim P_λ ≤ exp(nH(λ̄))`, with `λ̄ = λ/n` and
`exp` base 2. -/
theorem eq_6_16 {d n : ℕ} (hn : 0 < n) (lam : Partition d n) :
    (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (youngFrac lam)) / (n + d : ℝ) ^ (d * (d + 1) / 2) ≤
        (dimP lam : ℝ) ∧
      (dimP lam : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * shannonEntropy (youngFrac lam)) := by sorry

end HarrowThesis.QuantumTypes
