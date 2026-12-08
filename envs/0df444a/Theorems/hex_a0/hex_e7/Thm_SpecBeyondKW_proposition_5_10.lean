-- Prove2me | Theorems.hex_a0.hex_e7.Thm_SpecBeyondKW_proposition_5_10
-- name    : SpecBeyondKW.proposition_5_10
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:01.153524+00:00
-- url     : https://prove2.me/theorems/a0e7ba45-fb61-56cc-b0bf-b53fb52ec8a3
-- title:
--   Proposition 5.10 — rank-r spectrum estimation with O(r²(log log r)²/(ε⁴(log r)²)) copies
-- statement:
--   Let $\hat\beta$ be the output of the spectrum estimation algorithm of Figure 6 run on $n$ copies of a mixed state $\rho\in\mathbb C^{d\times d}$ of rank (at most) $r$. Then, with high constant probability, $d_{TV}(\hat\beta,\mathrm{spec}(\rho))\le\varepsilon$ so long as $n=O\big(r^2(\log\log r)^2/(\varepsilon^4(\log r)^2)\big)$.
--
--   Differences from the source:
--   - reading: the output of Figure 6 (which ends in the quoted local moment matching of [PTTW25, Theorem 7.1], not specified in the paper) → there exists a POVM on (ℂ^d)^{⊗n} with outcomes in ℝ^d (possibly continuous), depending on d, r, ε, n but not on ρ, with the guarantee; reason: the algorithm cannot be written down from this paper; the existential form is what the result asserts about Figure 6
--   - encoding: "so long as n = O(f)", "with high constant probability", log → ∃ C₀ > 0 absolute, ∀ n ≥ C₀·f, probability ≥ 0.99, natural logarithm; reason: sufficiency reading of O(·); 0.99 per Section 3.1; with log base 2, log log 2 = 0 would make n = 0 suffice at r = 2
--   - encoding: r (the bound is undefined at r = 1: log 1 = 0) → 2 ≤ r ≤ d; reason: excludes only the undefined case
--   - generalization: ρ of rank r → ρ of rank at most r; reason: Figure 6 works verbatim for rank ≤ r (purification into ℂ^d⊗ℂ^r exists); rank exactly r is a special case
-- source:
--   Pelecanos, Spilecki, Tang, Wright, The Keyl–Werner algorithm is not optimal for spectrum estimation, arXiv:2607.27117v1, Proposition 5.10, p. 45 (PDF 45)

import Mathlib
import Definitions.hex_0a.hex_5c.Def_SpecBeyondKW_Basic

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder

namespace SpecBeyondKW

open MixedCloning.Optimal

/-- **Proposition 5.10** (spectrum estimation for rank-`r` states), arXiv:2607.27117v1, p. 45. There is an absolute
constant `C₀ > 0` such that for all `2 ≤ r ≤ d`, every `ε > 0` and every
`n ≥ C₀ r² (ln ln r)² / (ε⁴ (ln r)²)`, there is a measurement of `n` copies (a POVM on
`(ℂ^d)^{⊗n}` with outcomes `β̂ ∈ ℝ^d`, possibly continuous, chosen before the state) such that for
every mixed state `ρ ∈ ℂ^{d×d}` of rank at most `r`, `d_TV(β̂, spec(ρ)) ≤ ε` with probability at
least `0.99`. (The paper's algorithm is Figure 6, which ends in a quoted local moment matching
step; the result is stated in its existential form.) -/
theorem proposition_5_10 :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d r : ℕ), 2 ≤ r → r ≤ d → ∀ ε : ℝ, 0 < ε → ∀ n : ℕ,
      C₀ * (r : ℝ) ^ 2 * Real.log (Real.log r) ^ 2 / (ε ^ 4 * Real.log r ^ 2) ≤ n →
      ∃ E : QAlgorithms.Measurements.OperatorPOVM (Fin n → Fin d) (Fin d → ℝ),
        ∀ (ρ : Matrix (Fin d) (Fin d) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ), ρ.rank ≤ r →
          copiesLaw E ρ hρ {β | dTV β (spec ρ) ≤ ε} ≥ ENNReal.ofReal 0.99 := by sorry

end SpecBeyondKW
