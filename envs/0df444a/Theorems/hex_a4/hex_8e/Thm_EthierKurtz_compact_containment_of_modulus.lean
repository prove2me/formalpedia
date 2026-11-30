-- Prove2me | Theorems.hex_a4.hex_8e.Thm_EthierKurtz_compact_containment_of_modulus
-- name    : EthierKurtz.compact_containment_of_modulus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:57:07.731474+00:00
-- url     : https://prove2.me/theorems/a48e97e9-7ba8-4eea-99e1-1dcd3b32e162
-- title:
--   Compact containment from tight initial values and a modulus bound
-- statement:
--   For each $n$ let $X_n$ be a process in $\mathbb R^d$ on a probability space $(\Omega_n,P_n)$, with time $t\ge0$. Assume:
--
--   1. the initial values are tight: for every $\eta>0$ there is $R$ with $P_n(|X_n(0)|>R)\le\eta$ for all large $n$;
--   2. the modulus condition holds: for all $T\ge0$ and $\varepsilon,\eta>0$ there is $\delta>0$ with
--   $$P_n\bigl(\exists\, s,t\in[0,T],\ |s-t|\le\delta,\ |X_n(s)-X_n(t)|\ge\varepsilon\bigr)\le\eta$$
--   for all large $n$.
--
--   Then compact containment holds: for every $T\ge0$ and $\eta>0$ there is $R$ with
--
--   $$
--   P_n\Bigl(\exists\, t\in[0,T]:\ |X_n(t)|>R\Bigr)\le\eta\quad\text{for all large } n.
--   $$
--
--   This is the elementary step that turns tight initial laws and controlled oscillations into the compact-containment condition of the relative-compactness criteria (Ethier–Kurtz, Chapter 3, Section 7).
--
--   **Formalization Note** The events need not be measurable; their probabilities are outer measures.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 3, Section 7, compact containment condition (7.9) and Theorem 7.2

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz

/-- (J) compact containment from a modulus bound and tight initial values. -/
theorem compact_containment_of_modulus {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {d : ℕ}
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (h0 : ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ᶠ n in atTop, P n {w | R < ‖X n 0 w‖} ≤ ENNReal.ofReal η)
    (hmod : ∀ T : ℝ≥0, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          ε ≤ ‖X n s w - X n t w‖} ≤ ENNReal.ofReal η)
    (T : ℝ≥0) (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ᶠ n in atTop, P n {w | ∃ t : ℝ≥0, t ≤ T ∧ R < ‖X n t w‖} ≤ ENNReal.ofReal η := by
  sorry
