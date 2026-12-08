-- Prove2me | Theorems.hex_64.hex_14.Thm_AntisymEnt_proposition_13
-- name    : AntisymEnt.proposition_13
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:04:26.389368+00:00
-- url     : https://prove2.me/theorems/6414082d-5e67-51ca-9694-543268fd99f5
-- title:
--   Proposition 13 — asymptotic continuity of $E^\infty_{R,\mathrm{sep}}$ and $E^\infty_{R,\mathrm{PPT}}$ with $\delta(\varepsilon)=2(\varepsilon+h(\varepsilon))$
-- statement:
--   The regularised relative entropy of entanglement $E^\infty_{R,\mathrm{sep}}$ is asymptotically continuous: there is a function $\delta$ with $\delta(\varepsilon)\to0$ as $\varepsilon\to0$ such that for all states $\rho,\sigma$ with $\|\rho-\sigma\|_1\le\varepsilon$,
--   $$|E^\infty_{R,\mathrm{sep}}(\rho)-E^\infty_{R,\mathrm{sep}}(\sigma)|\le\delta(\varepsilon)\log_2d,$$
--   where $d=d_Ad_B$ is the dimension of the system supporting $\rho$ and $\sigma$; $\delta(\varepsilon)$ can be taken as $2(\varepsilon+h(\varepsilon))$ ($0\le\varepsilon\le1$), $h$ the binary entropy. The same holds for $E^\infty_{R,\mathrm{PPT}}$.
--
--   Differences from the source:
--   - reading: "d is the dimension of the system supporting ρ and σ" → d = d_A · d_B, the dimension of ℂ^{d_A} ⊗ ℂ^{d_B}; reason: the proof applies Alicki–Fannes and log d bounds to the whole system
--   - reading: δ(ε) = 2(ε + h(ε)) without a range of ε → clause (a) for 0 ≤ ε ≤ 1, where the binary entropy is defined; clause (b), the existence of δ with δ(ε) → 0, for every ε ≥ 0; reason: h(ε) is the entropy of the distribution (ε, 1 − ε) (p. 16), defined for ε ∈ [0, 1]
--   - reading: log d → log₂ d; reason: the paper's entropies and bounds are in bits
--   - encoding: |E^∞(ρ) − E^∞(σ)| ≤ c → E^∞(ρ) ≤ E^∞(σ) + c and E^∞(σ) ≤ E^∞(ρ) + c in [0, ∞]; reason: for finite values this is the absolute-value bound, and it avoids real subtraction of possibly infinite values
--   - encoding: E^∞_R as the limit (9) → infimum over n ≥ 1; reason: as in Corollary 3 (subadditivity and Fekete), for both separable and PPT states (tensor products of PPT states are PPT)
--   - encoding: one δ "such that for all ‖ρ − σ‖₁ ≤ ε" → ∃ δ quantified before the local dimensions; reason: δ in the paper is a fixed function of ε, uniform over systems; log d carries the dimension
-- source:
--   Christandl, Schuch, Winter, Entanglement of the Antisymmetric State, arXiv:0910.4151v5, Proposition 13, p. 15

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures

open Matrix
open scoped ENNReal ComplexOrder

namespace AntisymEnt

/-- **Proposition 13** (arXiv:0910.4151v5, p. 15). The regularised relative entropy of
entanglement, with respect to separable states and with respect to PPT states, is asymptotically
continuous: (a) for states `ρ, σ` on `ℂ^{d_A} ⊗ ℂ^{d_B}` and `0 ≤ ε ≤ 1` with `‖ρ − σ‖₁ ≤ ε`,
`|E^∞(ρ) − E^∞(σ)| ≤ 2(ε + h(ε)) log₂ d`, `d = d_A d_B`, `h` the binary entropy (bits);
(b) there is one function `δ` with `δ(ε) → 0` as `ε → 0⁺` such that
`|E^∞(ρ) − E^∞(σ)| ≤ δ(ε) log₂ d` whenever `‖ρ − σ‖₁ ≤ ε`, in every dimension. The absolute value
is written as the two one-sided bounds in `[0, ∞]`. -/
theorem proposition_13 :
    (∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        (ρ σ : Matrix (α × β) (α × β) ℂ) (ε : ℝ), IsState ρ → IsState σ → 0 ≤ ε → ε ≤ 1 →
        traceNorm (ρ - σ) ≤ ε →
        let c := ENNReal.ofReal (2 * (ε + binEntropyBits ε) *
          Real.logb 2 ((Fintype.card α : ℝ) * Fintype.card β))
        regRelEntSep ρ ≤ regRelEntSep σ + c ∧ regRelEntSep σ ≤ regRelEntSep ρ + c ∧
          regRelEntPPT ρ ≤ regRelEntPPT σ + c ∧ regRelEntPPT σ ≤ regRelEntPPT ρ + c) ∧
    ∃ δ : ℝ → ℝ, Filter.Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
      ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
        (ρ σ : Matrix (α × β) (α × β) ℂ) (ε : ℝ), IsState ρ → IsState σ → 0 ≤ ε →
        traceNorm (ρ - σ) ≤ ε →
        let c := ENNReal.ofReal (δ ε * Real.logb 2 ((Fintype.card α : ℝ) * Fintype.card β))
        regRelEntSep ρ ≤ regRelEntSep σ + c ∧ regRelEntSep σ ≤ regRelEntSep ρ + c ∧
          regRelEntPPT ρ ≤ regRelEntPPT σ + c ∧ regRelEntPPT σ ≤ regRelEntPPT ρ + c := by sorry

end AntisymEnt
