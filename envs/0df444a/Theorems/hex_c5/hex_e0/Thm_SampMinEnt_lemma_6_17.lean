-- Prove2me | Theorems.hex_c5.hex_e0.Thm_SampMinEnt_lemma_6_17
-- name    : SampMinEnt.lemma_6_17
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:13:15.823501+00:00
-- url     : https://prove2.me/theorems/c5e0943a-82e5-5d0b-911c-79c02ddf81e7
-- title:
--   Lemma 6.17, p. 39 — $\Pr_y[H^\delta_{\min}(Z|E,Y=y)\ge k]\ge1-\varepsilon$ implies $H^{\delta+\varepsilon}_{\min}(Z|YE)\ge k$
-- statement:
--   Let $\rho_{ZYE}=\sum_yP_Y(y)|y\rangle\langle y|\otimes\rho_{ZE|Y=y}$ with states $\rho_{ZE|Y=y}$, $\delta\ge0$ and $k\in\mathbb R$. If $\Pr_{y\sim P_Y}[H^\delta_{\min}(Z|E)_{\rho_{ZE|Y=y}}\ge k]\ge1-\varepsilon$, then $H^{\delta+\varepsilon}_{\min}(Z|YE)_\rho\ge k$.
--
--   Logarithms are binary.
--
--   Differences from the source:
--   - encoding: ρ_ZYE with Y classical (Appendix A: Σ_y P_Y(y)|y⟩⟨y| ⊗ ρ_{ZE|Y=y}) → the cq operator built from a distribution P_Y and states ρ_{ZE|Y=y} (arbitrary where P_Y(y) = 0); reason: the conditional states are only defined where P_Y(y) > 0; those carry no weight
--   - encoding: δ a smoothing parameter → hypothesis δ ≥ 0; reason: smooth entropies are defined for parameters ≥ 0 (p. 17); for δ < 0 the ball is empty
--   - encoding: system order ZYE → Z ⊗ (Y ⊗ E); reason: conditioning system YE as the second factor
--   - encoding: entropies in ℝ ∪ {+∞} with +∞ for the zero operator (p. 17) → EReal values, never ⊥; reason: Lean convention; same instances
-- source:
--   R. König, R. Renner, Sampling of min-entropy relative to quantum knowledge, arXiv:0712.4291v1, Lemma 6.17, p. 39 (PDF 39)

import Mathlib
import Definitions.hex_8a.hex_0f.Def_SampMinEnt_Operators
import Definitions.hex_cf.hex_80.Def_SampMinEnt_Entropy
import Definitions.hex_1a.hex_59.Def_SampMinEnt_Samplers

open Matrix
open scoped ComplexOrder

/-!
König, Renner, arXiv:0712.4291v1, Lemma 6.17, p. 39: "Let ρ_ZYE be such that
Pr_y[H^δ_min(Z|E, Y = y) ≥ k] ≥ 1 − ε. Then H^{δ+ε}_min(Z|YE) ≥ k." Appendix A, p. 44: "Let
ρ_YZE = Σ_y P_Y(y)|y⟩⟨y| ⊗ ρ_{ZE|Y=y}."
`Y` is classical with distribution `P_Y`; `ρ_{ZE|Y=y}` is a state for every `y` (arbitrary when
`P_Y(y) = 0`); `H^δ_min(Z|E, Y = y)` is the smooth min-entropy of `ρ_{ZE|Y=y}`. The system order is
`Z ⊗ (Y ⊗ E)`.
-/

namespace SampMinEnt

/-- Lemma 6.17 for a state classical on `Y`, `δ ≥ 0`, any real `k`. -/
theorem lemma_6_17 {z y e : Type} [Fintype z] [DecidableEq z] [Fintype y] [DecidableEq y]
    [Fintype e] [DecidableEq e] (PY : y → ℝ) (hPY : IsProbDist PY)
    (ρc : y → Matrix (z × e) (z × e) ℂ) (hρc : ∀ t, IsDensity (ρc t)) (δ ε k : ℝ) (hδ : 0 ≤ δ)
    (hk : 1 - ε ≤ prob PY (fun t => ((k : ℝ) : EReal) ≤ HminSmooth δ (ρc t))) :
    let ρ : Matrix (z × (y × e)) (z × (y × e)) ℂ := Matrix.of fun p q =>
      if p.2.1 = q.2.1 then (PY p.2.1 : ℂ) * ρc p.2.1 (p.1, p.2.2) (q.1, q.2.2) else 0
    ((k : ℝ) : EReal) ≤ HminSmooth (δ + ε) ρ := by sorry

end SampMinEnt
