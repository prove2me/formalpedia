-- Prove2me | Theorems.hex_5d.hex_6e.Thm_EthierKurtz_cadlag_coupling_of_fdd_and_modulus
-- name    : EthierKurtz.cadlag_coupling_of_fdd_and_modulus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:56:50.381361+00:00
-- url     : https://prove2.me/theorems/5d6e0361-e28b-5e94-a321-0a19f0832ba3
-- title:
--   Coupling form of convergence from finite-dimensional laws and a modulus bound
-- statement:
--   For each $n$ let $X_n$ be an $\mathbb R^d$-valued process with measurable coordinates and càdlàg paths on $(\Omega_n,P_n)$. Let $L$ be a probability law on continuous paths $C_{\mathbb R^d}[0,\infty)$. Assume:
--
--   1. (**finite-dimensional convergence**) for all times $t_1,\dots,t_m\ge0$, the law of $(X_n(t_1),\dots,X_n(t_m))$ converges weakly to the law of $(x(t_1),\dots,x(t_m))$ under $L$;
--   2. (**modulus condition**) for all $T\ge0$ and $\varepsilon,\eta>0$ there is $\delta>0$ with
--   $$P_n\bigl(\exists\, s,t\le T,\ |s-t|\le\delta,\ |X_n(s)-X_n(t)|\ge\varepsilon\bigr)\le\eta$$
--   for all large $n$.
--
--   Then $X_n\Rightarrow L$ in the following coupling form. There is a probability space carrying a continuous process $Z$ with law $L$ and càdlàg processes $Z_n$ such that:
--
--   - each $Z_n$ has the same complete path law as $X_n$, for every $n$;
--   - almost surely, $Z_n\to Z$ uniformly on every compact time interval.
--
--   This combines Ethier–Kurtz, Chapter 3, Theorem 7.8 (finite-dimensional convergence plus relative compactness) with Theorem 10.2 (continuous limits) and the Skorohod representation, Theorem 1.8.
--
--   **Formalization Note** The conclusion is stated on the product of the continuous-path subtype with a sequence of càdlàg-path subtypes. The first marginal is $L$.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 3, Theorem 7.8, Theorem 10.2 and Theorem 1.8

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz

/-- (A) full-sequence coupling from finite-dimensional convergence and a modulus bound. -/
theorem cadlag_coupling_of_fdd_and_modulus {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {d : ℕ} (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (hXmeas : ∀ n t, Measurable (X n t)) (hXpath : ∀ n, HasCadlagPaths (X n))
    (L : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
    (hfdd : ∀ (m : ℕ) (τ : Fin m → ℝ≥0),
      TendstoInDistribution (fun n w i => X n (τ i) w) atTop
        (fun (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) i => x.val (τ i))
        P (L : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}))
    (hmod : ∀ T : ℝ≥0, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          ε ≤ ‖X n s w - X n t w‖} ≤ ENNReal.ofReal η) :
    ∃ Q : Measure
      ({x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} ×
        (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) //
          (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)})),
      IsProbabilityMeasure Q ∧
      (∀ n, Measure.map (fun z => (z.2 n).val) Q =
        Measure.map (fun w t => X n t w) (P n)) ∧
      Measure.map (fun z => z.1) Q = (L : Measure _) ∧
      (∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε) := by sorry
