-- Prove2me | Theorems.hex_5f.hex_52.Thm_BHPRindler_eq_89_90
-- name    : BHPRindler.eq_89_90
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T08:55:02.661203+00:00
-- url     : https://prove2.me/theorems/5f5293e4-83c3-5e65-8060-f901a8a03ed2
-- title:
--   Eqs. (89)–(90) — the entropies $H(A)_\rho$ and $H(C)_\rho$ as series
-- statement:
--   Let $d\ge2$, $0\le z<1$, $T_{d,z}=\frac1d(1-z)^{d+1}$ and $\log=\log_2$. The series below converge, $H(A)_\rho=H(\rho_A)$ and $H(C)_\rho=H(\rho_C)$ are finite, and
--   $$H(A)_\rho=-\log T_{d,z}-(1+d)\frac{z}{1-z}\log z-T_{d,z}\sum_{k\ge1}\binom{d+k-1}{k}k z^{k-1}\log k,$$
--   $$H(C)_\rho=-\log T_{d,z}-(1+d)\frac{z}{1-z}\log z-T_{d,z}\sum_{k\ge1}\binom{d+k-2}{k-1}(d+k-1)z^{k-1}\log(d+k-1).$$
--   At $z=0$ the term $\frac{z}{1-z}\log z$ is $0$ (convention $0\log0=0$).
--
--   Differences from the source:
--   - reading: log → Real.logb 2; reason: capacities are in qubits/bits per channel use (Figs. 6–8, standing assumption)
--   - encoding: series Σ_{k=1}^∞ → tsum over k′ = k − 1 ∈ ℕ with Summable asserted; reason: reindexing; convergence is concluded, never assumed
--   - encoding: entropies of infinite-dimensional states (real numbers in the paper) → DepolGaussian.vnEntropy ∈ [0, ∞] with finiteness (≠ ⊤) concluded and .toReal taken; reason: the conclusion asserts finiteness, so toReal carries no junk value
--   - encoding: z ∈ (0,1) with 0·log 0 = 0 at z = 0 → 0 ≤ z < 1 with Real.logb 2 0 = 0; reason: at z = 0 the factor z makes the term 0 either way; same values
--   - encoding: Definition 11: E(ψ) = Tr_C U ψ U† with U = ⊗ᵢ U_{AᵢCᵢ}(r) on the full Fock space → E(ρ) = Tr_C(VρV†) with V the isometry (50)/(74) from the d-rail input ℂ^d into ℓ²(⊕_{k≥1}Sym^k ⊗ ⊕_{k≥0}Sym^k), extended linearly to mixed inputs; reason: the channel is only applied to the d-rail input (44), where (47)–(50) give exactly this action; z = tanh² r, (1−z)^{(d+1)/2} = 1/cosh^{d+1} r
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Eqs. (89)-(90), p. 32

import Mathlib
import Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep

open Matrix Filter Topology
open scoped Kronecker ComplexOrder ComplexConjugate

namespace BHPRindler

/-- **Eqs. (89)–(90)** (arXiv:1007.0997v3, p. 32). For `d ≥ 2` and `0 ≤ z < 1`, with
`T_{d,z} = (1/d)(1−z)^{d+1}` and `log = log₂`, the entropies of `ρ_A = E(π_A)` and `ρ_C = E_c(π_A)`
are finite, the series converge, and
`H(A)_ρ = −log T_{d,z} − (1+d) (z/(1−z)) log z − T_{d,z} ∑_{k≥1} C(d+k−1,k) k z^{k−1} log k`,
`H(C)_ρ = −log T_{d,z} − (1+d) (z/(1−z)) log z − T_{d,z} ∑_{k≥1} C(d+k−2,k−1) (d+k−1) z^{k−1} log(d+k−1)`
(sums reindexed by `k = k' + 1`; at `z = 0` the `log z` term is `0` since `log 0 = 0` in Lean). -/
theorem eq_89_90 (d : ℕ) (hd : 2 ≤ d) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z < 1) :
    let SA : ℕ → ℝ := fun k =>
      ((d + k).choose (k + 1) : ℝ) * ((k : ℝ) + 1) * z ^ k * Real.logb 2 ((k : ℝ) + 1)
    let SC : ℕ → ℝ := fun k =>
      ((d - 1 + k).choose k : ℝ) * ((d : ℝ) + k) * z ^ k * Real.logb 2 ((d : ℝ) + k)
    Summable SA ∧ Summable SC ∧
    DepolGaussian.vnEntropy (rhoA d z) ≠ ⊤ ∧ DepolGaussian.vnEntropy (rhoC d z) ≠ ⊤ ∧
    (DepolGaussian.vnEntropy (rhoA d z)).toReal =
      -Real.logb 2 (Tdz d z) - (1 + d) * (z / (1 - z)) * Real.logb 2 z - Tdz d z * ∑' k, SA k ∧
    (DepolGaussian.vnEntropy (rhoC d z)).toReal =
      -Real.logb 2 (Tdz d z) - (1 + d) * (z / (1 - z)) * Real.logb 2 z - Tdz d z * ∑' k, SC k := by sorry

end BHPRindler
