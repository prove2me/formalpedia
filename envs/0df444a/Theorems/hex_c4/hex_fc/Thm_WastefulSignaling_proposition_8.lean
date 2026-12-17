-- Prove2me | Theorems.hex_c4.hex_fc.Thm_WastefulSignaling_proposition_8
-- name    : WastefulSignaling.proposition_8
-- status  : Open
-- author  : @Shuze Chen
-- created : 2026-12-16T20:24:19.219336+00:00
-- url     : https://prove2.me/theorems/c4fc868f-c58f-5928-b136-b2162001c5c6
-- title:
--   Waste equals the expected runner-up value over own value
-- statement:
--   For a multiplicative environment satisfying Assumption 1 with $B$ bounded, any separating equilibrium, any $N\ge2$, and independent $Y_1,\dots,Y_{N-1}$ each with CDF $G=x^{1/(N-1)}$, where $x=B\circ v^{-1}$ is normalised by $\sup B$ and $v=1/S$: with $Y=\max_jY_j$, $W(\theta)=\dfrac{E[Y\mid Y<v(\theta)]}{v(\theta)}$ for every $\theta\in(0,\bar\theta\rangle$, where $E[Y\mid Y<v]=E[Y\mathbf 1\{Y<v\}]/P(Y<v)$.
--
--   Differences from the source:
--   - reading: W defined from the separating equilibrium (Appendix A: mixed strategies) → every pure separating equilibrium A (IsSeparatingEqPure); reason: Proposition 2 (p. 19): every separating equilibrium is pure, and W(θ) = C(A(θ),θ)/V(θ) is defined from its strategy A
--   - encoding: θ̄ ∈ (0, ∞], Θ = [0, θ̄⟩, costs in ℝ≥0 ∪ {∞}, 0·∞ = 0 → θ̄ : ℝ≥0∞, Θ = typeSpace θ̄, C : ℝ → ℝ → ℝ≥0∞ (ENNReal multiplication has 0·∞ = 0), S(0) = ∞ via ENNReal rpow; reason: Lean convention; same instances
--   - reading: normalize sup B = 1 (a rescaling of stakes) → x = (B/sup_Θ B) ∘ v⁻¹ for any stakes s > 0 and bounded B; reason: the paper normalizes sup B = 1 as a rescaling of stakes, which does not change W by Theorem 1; dividing by sup B inside x gives the same G for every s
--   - encoding: values distributed according to G (26); Y the highest of the other N − 1 values → Y_j : Ω → ℝ independent and measurable with P(Y_j ≤ u) = rewardCDF(u)^{1/(N−1)}, Y = ⨆_j Y_j over Fin (N − 1); reason: Lean convention; rewardCDF extends x to ℝ as a CDF
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Proposition 8, p. 33 (PDF p. 34)

import Mathlib
import Definitions.hex_29.hex_63.Def_WastefulSignaling_Assumption1
import Definitions.hex_48.hex_6c.Def_WastefulSignaling_SeparatingEq
import Definitions.hex_e8.hex_b5.Def_WastefulSignaling_WasteRatio
import Definitions.hex_38.hex_4c.Def_WastefulSignaling_Multiplicative
import Definitions.hex_e2.hex_90.Def_WastefulSignaling_AllPay

open Set MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WastefulSignaling

/-- **Proposition 8** (Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3,
Proposition 8, p. 33 (PDF p. 34), with the construction on pp. 31–32). The waste ratio
satisfies, for any number of bidders `N ≥ 2` and type `θ > 0`,
`W(θ) = E[Y | Y < v(θ)]/v(θ)`, where `Y` is the (random) highest value among the other `N − 1`
bidders.

**Formalization Note.** Multiplicative costs with `B` bounded on `Θ` (Appendix F.2); `A` any
separating equilibrium. The other bidders' values `Y_j`, `j ∈ Fin (N − 1)`, are independent
random variables on a probability space, each with CDF `G = valueCDF = x^{1/(N−1)}` (26), where
`x = rewardCDF` is the reward schedule `B ∘ v⁻¹` normalised by `sup B` (the paper's
normalisation `sup B = 1`, a rescaling of stakes) and extended to `ℝ` as a CDF. `Y = max_j Y_j`
and `E[Y | Y < v] = E[Y · 1{Y < v}]/P(Y < v)`. `v(θ) = 1/S(θ)`. -/
theorem proposition_8 (θbar : ℝ≥0∞) (s : ℝ) (B D : ℝ → ℝ) (S : ℝ → ℝ≥0∞)
    (henv : IsMultiplicativeEnv θbar s B D S) (hB : BddAbove (B '' typeSpace θbar))
    (A : ℝ → ℝ) (hA : IsSeparatingEqPure θbar (fun t => s * B t) (mulCost D S) A)
    (N : ℕ) (hN : 2 ≤ N) {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Fin (N - 1) → Ω → ℝ) (hYm : ∀ j, Measurable (Y j))
    (hind : iIndepFun Y P)
    (hlaw : ∀ j u, P {ω | Y j ω ≤ u} =
      ENNReal.ofReal (valueCDF θbar B S N u))
    (θ : ℝ) (hθ : θ ∈ posTypes θbar) :
    waste (fun t => s * B t) (mulCost D S) A θ =
      ((∫ ω, Set.indicator {ω | (⨆ j, Y j ω) < valueOf S θ} (fun ω => ⨆ j, Y j ω) ω ∂P) /
          (P {ω | (⨆ j, Y j ω) < valueOf S θ}).toReal) / valueOf S θ := by sorry

end WastefulSignaling
