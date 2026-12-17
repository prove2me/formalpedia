-- Prove2me | Theorems.hex_84.hex_43.Thm_ShortPathDequant_theorem_2_4
-- name    : ShortPathDequant.theorem_2_4
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:21.656471+00:00
-- url     : https://prove2.me/theorems/8443df2f-e56d-588e-8f25-af38782cd818
-- title:
--   Black-box exact optimization from threshold and successful-set exponents
-- statement:
--   Work on $\Omega_n=\{-1,1\}^n$ with an objective $H$, $\eta\in(0,1)$ and $T_\eta=\{x:H(x)\le(1-\eta)H_{\min}\}$. Fix in advance the $o(n)$ functions $g_1,g_2$ and a polynomial bound $p(n)$ on the cost of one raw sample with its membership test in $T_\eta$. Suppose that
--
--   1. $T_\eta$ is testable in time $p(n)$;
--   2. $S_\eta\subseteq T_\eta$;
--   3. each $x\in T_\eta$ has a search region $N_\eta(x)$;
--   4. $N_\eta(x)$ contains an optimum assignment for every $x\in S_\eta$;
--   5. $|T_\eta|\le2^{(1-\gamma_\eta)n}$;
--   6. $|S_\eta|\ge2^{\kappa_\eta n-g_1(n)}$;
--   7. $N_\eta(x)$ can be exhaustively searched in $2^{\kappa_\eta n+g_2(n)}$ steps for every $x\in T_\eta$.
--
--   Then there is $f=o(n)$, independent of $n$, $H$ and the exponents, such that rejection-sampling conditioning-and-search finds an optimum assignment in expected time
--   $$2^{(1-c_\eta)n+f(n)},\qquad c_\eta=\min\{\gamma_\eta,\kappa_\eta\}.$$
--
--   Once the two exponents are known, the running-time exponent of the algorithm is explicit.
--
--   Differences from the source:
--   - generalization: exponents γ_η, κ_η of the black-box assumptions → arbitrary real exponents that may depend on the instance, with the o(n) functions fixed before n and the instance; reason: Theorem 4.5's application needs instance-dependent exponents; fixed constants are a special case
--   - encoding: o(n) / for all sufficiently large n → a function f with f(n)/n → 0 chosen before n and the instance, with the bound stated for every n (no threshold n₀) (depending only on g₁, g₂ and the polynomial p); reason: the standard reading of the asymptotic notation; an instance-dependent o(n) would be meaningless
--   - encoding: an optimum assignment can be found (by the algorithm of the proof) → the expected step count of rejection-sampling conditioning-and-search with raw-sample cost p(n) and the given search costs; reason: the proof's algorithm (Corollary 2.3) is the witness; Lean has no machine model
-- source:
--   Le Gall and Tamaki, Dequantizing Short-Path Quantum Algorithms, arXiv:2604.12131v1, Theorem 2.4, p. 10 (PDF 12)

import Mathlib
import Definitions.hex_dc.hex_01.Def_ShortPathDequant_Basic
import Definitions.hex_c5.hex_0b.Def_ShortPathDequant_Framework

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

namespace ShortPathDequant

/-- **Theorem 2.4** (Black-box exact optimization from threshold and successful-set bounds),
arXiv:2604.12131v1, p. 10 (PDF 12).

Fix the `o(n)` functions `g₁, g₂` of assumptions 6–7 and the polynomial cost `p(n)` of one raw
sample of `{−1, 1}^n` with its membership test in `T_η` (assumption 1). Then there is `f = o(n)`
such that for every `n`, every objective `H` on `{−1, 1}^n`, every `η ∈ (0, 1)` and all exponents
`γ_η, κ_η` (which may depend on the instance): if `S_η ⊆ T_η` (assumption 2), the regions
`N_η(x)` (assumption 3) contain an optimum for `x ∈ S_η` (assumption 4),
`|T_η| ≤ 2^{(1−γ_η)n}` (5), `|S_η| ≥ 2^{κ_η n − g₁(n)}` (6) and every `N_η(x)`, `x ∈ T_η`, is
searched in `2^{κ_η n + g₂(n)}` steps (7), then rejection-sampling conditioning-and-search finds an
optimum in expected time `2^{(1 − min{γ_η, κ_η})n + f(n)}`. -/
theorem theorem_2_4 (g₁ g₂ : ℕ → ℝ) (hg₁ : IsLittleON g₁) (hg₂ : IsLittleON g₂)
    (p : ℕ → NNReal) (hp : ∃ (A : NNReal) (d : ℕ), ∀ n, p n ≤ A * ((n : NNReal) + 1) ^ d) :
    ∃ f : ℕ → ℝ, IsLittleON f ∧
      ∀ (n : ℕ) (H : Cube n → ℝ) (η γ κ : ℝ), 0 < η → η < 1 →
      ∀ (S : Finset (Cube n)) (region : Cube n → Finset (Cube n))
        (searchCost : Cube n → ℝ≥0∞),
        S ⊆ thresholdSet H η →
        (∀ x ∈ S, ∃ y ∈ region x, H y = Hmin H) →
        ((thresholdSet H η).card : ℝ) ≤ 2 ^ ((1 - γ) * n) →
        (2 : ℝ) ^ (κ * n - g₁ n) ≤ S.card →
        (∀ x ∈ thresholdSet H η, searchCost x ≤ ENNReal.ofReal (2 ^ (κ * n + g₂ n))) →
        ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (Z : ℕ → Ω → Cube n), IsUniformSource P Z →
          ∫⁻ ω, rsSteps (thresholdSet H η) region (fun y => decide (H y = Hmin H))
              (p n : ℝ≥0∞) searchCost (fun j => Z j ω) ∂P
            ≤ ENNReal.ofReal (2 ^ ((1 - min γ κ) * n + f n)) := by sorry

end ShortPathDequant
