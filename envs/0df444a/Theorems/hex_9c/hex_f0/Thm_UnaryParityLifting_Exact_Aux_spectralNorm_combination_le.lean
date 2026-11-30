-- Prove2me | Theorems.hex_9c.hex_f0.Thm_UnaryParityLifting_Exact_Aux_spectralNorm_combination_le
-- name    : UnaryParityLifting.Exact.Aux.spectralNorm_combination_le
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T04:11:27.729695+00:00
-- url     : https://prove2.me/theorems/9cf021da-a4ed-4376-bc28-c38bdab0d506
-- title:
--   Triangle inequality for the Walsh–Fourier norm
-- statement:
--   For real functions $f_i$ on $\{0,1\}^n$ and real scalars $c_i$ ($i$ in a finite set $s$),
--   $$\Big\|\sum_{i\in s}c_if_i\Big\|_1\le\sum_{i\in s}|c_i|\,\|f_i\|_1,$$
--   where $\|\cdot\|_1$ is the Walsh–Fourier norm $\sum_U|\widehat f(U)|$. This is the triangle inequality "$\|\mathbb E_\sigma f_\sigma\|_1\le\mathbb E_\sigma\|f_\sigma\|_1$" (p.10) used in Lemmas 3.8 and 4.1.
-- source:
--   Alekseev, Lifting to Unary Sherali–Adams over Parities, STOC 2027 submission #567 (October 2026), https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/567.pdf, p.10, paragraph 'Fourier norm'; p.14, proof of Lemma 4.1

import Mathlib
import Definitions.hex_d3.hex_82.Def_FourierEntropyApprox_fourierCoeff

namespace UnaryParityLifting.Exact.Aux

theorem spectralNorm_combination_le {n : ℕ} {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (f : ι → FourierEntropyApprox.Cube n → ℝ) :
    FourierEntropyApprox.spectralNorm (fun z => ∑ i ∈ s, c i * f i z) ≤
      ∑ i ∈ s, |c i| * FourierEntropyApprox.spectralNorm (f i) := by sorry

end UnaryParityLifting.Exact.Aux
