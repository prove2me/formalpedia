-- Prove2me | Theorems.hex_71.hex_66.Thm_EthierKurtz_diffusion_limit_of_localized_generator
-- name    : EthierKurtz.diffusion_limit_of_localized_generator
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:32:01.85967+00:00
-- url     : https://prove2.me/theorems/7166f195-f934-447f-ab9f-a9c60802bb84
-- title:
--   Localized C-tightness and generator identity give continuous diffusion limits
-- statement:
--   **Abstract localized convergence theorem for continuous diffusion limits.** This is the weak-convergence half of the proof of Ethier–Kurtz, Chapter 7, Theorem 4.1: it isolates what the proof needs from the prelimit processes.
--
--   Let $a$ and $b$ be continuous coefficient fields on $\mathbb R^d$ with generator
--
--   $$
--   Gf(x)=\tfrac12\sum_{i,j}a_{ij}(x)\,\partial_i\partial_jf(x)+\sum_i b_i(x)\,\partial_if(x),
--   $$
--
--   and assume the continuous-path martingale problem for $G$ is well posed for every initial law. For each $n$ let $X_n$ be a càdlàg process in $\mathbb R^d$ on $(\Omega_n,P_n)$. Put $\tau_n^r=\inf\{t:|X_n(t)|\ge r\text{ or }|X_n(t-)|\ge r\}$ and $X_n^r(t)=X_n(t\wedge\tau_n^r)$. Assume:
--
--   1. (**localized C-tightness**) for all $r>0$, $T\ge0$ and $\varepsilon,\eta>0$ there is $\delta>0$ with
--   $$P_n\bigl(\exists\, s,t\le T,\ |s-t|\le\delta,\ |X_n^r(s)-X_n^r(t)|\ge\varepsilon\bigr)\le\eta$$
--   for all large $n$;
--   2. (**localized generator identity**) for every $r>0$, every smooth $f$ whose support has closure inside $\{|x|<r\}$, all times $q_1,\dots,q_k\le s\le t$ and all bounded continuous $h_i$,
--   $$E_n\Bigl[\Bigl(f(X_n^r(t))-f(X_n^r(s))-\int_s^tGf(X_n^r(u))\,du\Bigr)\prod_i h_i(X_n^r(q_i))\Bigr]\to0;$$
--   3. (**initial convergence**) the laws of $X_n(0)$ converge weakly to $\nu$.
--
--   Then $X_n$ converges in distribution to the unique continuous solution of the martingale problem for $(G,\nu)$. Concretely, there is a probability space carrying a continuous process $Z$ and càdlàg processes $Z_n$ with these properties:
--
--   - each $Z_n$ has the same complete path law as $X_n$;
--   - $Z$ solves the martingale problem for $(G,\nu)$;
--   - almost surely, $Z_n\to Z$ uniformly on every compact time interval.
--
--   Localization is removed through well-posedness of the stopped martingale problem (Ethier–Kurtz, Chapter 4, Theorem 6.1). This rules out explosion of the prelimit processes. Limit points are then identified with the unique solution, and full path convergence follows.
--
--   **Formalization Note** The joint realization is the continuous-limit Skorohod representation used in the main mission statement. The space is a product of continuous paths with sequences of càdlàg paths.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 7, Section 4, proof of Theorem 4.1 (printed pp. 354-355), conditions (4.1)-(4.7); Chapter 4, Theorem 6.1 (stopped martingale problem) and Chapter 3, Theorem 10.2 and Proposition 5.3 (continuous limits)

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator
import Definitions.hex_7b.hex_37.Def_EthierKurtz_IsContinuousDiffusionLaw

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz

/-- Abstract convergence theorem: localized C-tightness, a localized generator identity in the
limit, initial convergence and well-posedness give full path convergence. -/
theorem diffusion_limit_of_localized_generator
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b)
    (hwellposed : ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      ∃! Q : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x},
        IsContinuousDiffusionLaw a b ν
          (Q : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
          (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) => x.val t))
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (hXmeas : ∀ n t, Measurable (X n t))
    (hXpath : ∀ n, HasCadlagPaths (X n))
    (hmod : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          ε ≤ ‖stoppedProcess (X n) (diffusionExit (X n) r) s w -
            stoppedProcess (X n) (diffusionExit (X n) r) t w‖} ≤ ENNReal.ofReal η)
    (hgen : ∀ r : ℝ, 0 < r → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f →
      tsupport f ⊆ Metric.ball 0 r →
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n => ∫ w,
        (f (stoppedProcess (X n) (diffusionExit (X n) r) t w) -
          f (stoppedProcess (X n) (diffusionExit (X n) r) s w) -
          ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
            (stoppedProcess (X n) (diffusionExit (X n) r) u.toNNReal w)) *
        ∏ i, h i (stoppedProcess (X n) (diffusionExit (X n) r) (q i) w) ∂P n)
        atTop (𝓝 0))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hinitial : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n => ∫ w, f (X n 0 w) ∂P n) atTop (𝓝 (∫ x, f x ∂ν))) :
    ∃ Q : Measure
      ({x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} ×
        (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) //
          (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)})),
      IsProbabilityMeasure Q ∧
      (∀ n, Measure.map (fun z => (z.2 n).val) Q =
        Measure.map (fun w t => X n t w) (P n)) ∧
      IsContinuousDiffusionLaw a b ν Q (fun t z => z.1.val t) ∧
      (∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε) := by sorry
