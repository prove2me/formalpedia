-- Prove2me | Theorems.hex_4b.hex_5a.Thm_EthierKurtz_diffusion_stopped_generator_limit
-- name    : EthierKurtz.diffusion_stopped_generator_limit
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:32:00.797488+00:00
-- url     : https://prove2.me/theorems/4b5a05e0-3f24-40b2-871d-9fd786bca406
-- title:
--   Localized generator identity for the stopped processes in the limit
-- statement:
--   **Localized generator identity in the limit.** This is the identification half of the proof of the state-dependent diffusion approximation.
--
--   The setting and hypotheses are exactly those of Ethier–Kurtz, Chapter 7, Theorem 4.1, minus well-posedness and initial convergence. So $X_n$, $B_n$, $A_n$ are càdlàg, $M_n=X_n-B_n$ and $M_n^iM_n^j-A_n^{ij}$ are local martingales for the joint natural filtration, and the localized jump and characteristic conditions (4.3)–(4.7) hold. Let $\tau_n^r=\inf\{t:|X_n(t)|\ge r\text{ or }|X_n(t-)|\ge r\}$ and $X_n^r(t)=X_n(t\wedge\tau_n^r)$. Let
--
--   $$
--   Gf(x)=\tfrac12\sum_{i,j}a_{ij}(x)\,\partial_i\partial_jf(x)+\sum_i b_i(x)\,\partial_if(x).
--   $$
--
--   Fix $r>0$ and a smooth $f$ whose support has closure inside the open ball $\{|x|<r\}$. Fix times $0\le q_1,\dots,q_k\le s\le t$ and bounded continuous functions $h_1,\dots,h_k$ on $\mathbb R^d$. Then
--
--   $$
--   \lim_{n\to\infty}E_n\Bigl[\Bigl(f(X_n^r(t))-f(X_n^r(s))-\int_s^t Gf(X_n^r(u))\,du\Bigr)\prod_{i=1}^k h_i(X_n^r(q_i))\Bigr]=0 .
--   $$
--
--   So the stopped processes satisfy the martingale-problem identities for $G$ asymptotically, for every test function supported strictly inside the localization ball. Combined with C-tightness, this shows that every limit point of $\{X_n^r\}$ solves the martingale problem for $G$ until it leaves the ball of radius $r$.
--
--   **Formalization Note** The time integral is an interval integral over $[s,t]\subset\mathbb R$, and the path is evaluated at `u.toNNReal`. The integrand is bounded, so all expectations are finite.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 7, Section 4, proof of Theorem 4.1 (printed pp. 354-355), conditions (4.1)-(4.7)

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_67.hex_f1.Def_EthierKurtz_IsSourceLocalMartingale
import Definitions.hex_31.hex_ed.Def_EthierKurtz_diffusionExit
import Definitions.hex_46.hex_83.Def_EthierKurtz_expectedStoppedMaxJump
import Definitions.hex_8a.hex_3e.Def_EthierKurtz_diffusionDiscrepancy
import Definitions.hex_3a.hex_84.Def_EthierKurtz_diffusionMatrixOperator

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz

/-- Localized generator identity in the limit. -/
theorem diffusion_stopped_generator_limit
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b) (hapos : ∀ x, (a x).PosSemidef)
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X B : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (A : ∀ n, ℝ≥0 → Ω n → Matrix (Fin d) (Fin d) ℝ)
    (hXmeas : ∀ n t, Measurable (X n t)) (hBmeas : ∀ n t, Measurable (B n t))
    (hAmeas : ∀ n t i j, Measurable (fun w => A n t w i j))
    (hXpath : ∀ n, HasCadlagPaths (X n)) (hBpath : ∀ n, HasCadlagPaths (B n))
    (hApath : ∀ n i j, HasCadlagPaths (fun t w => A n t w i j))
    (hAsym : ∀ n t w i j, A n t w i j = A n t w j i)
    (hAinc : ∀ n w s t, s < t → (A n t w - A n s w).PosSemidef)
    (ℱ : ∀ n, Filtration ℝ≥0 (mΩ n))
    (hℱ : ∀ n t, ℱ n t = ⨆ s : {s : ℝ≥0 // s ≤ t},
      (MeasurableSpace.comap (X n s.val) inferInstance ⊔
        MeasurableSpace.comap (B n s.val) inferInstance ⊔
        ⨆ i : Fin d, ⨆ j : Fin d,
          MeasurableSpace.comap (fun w => A n s.val w i j) inferInstance))
    (hM : ∀ n i, IsSourceLocalMartingale (P n) (ℱ n)
      (fun t w => X n t w i - B n t w i))
    (hMM : ∀ n i j, IsSourceLocalMartingale (P n) (ℱ n)
      (fun t w => (X n t w i - B n t w i) * (X n t w j - B n t w j) - A n t w i j))
    (hXjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => expectedStoppedMaxJump (P n) (X n) 2 T (diffusionExit (X n) r))
        atTop (𝓝 0))
    (hBjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T →
      Tendsto (fun n => expectedStoppedMaxJump (P n) (B n) 2 T (diffusionExit (X n) r))
        atTop (𝓝 0))
    (hAjump : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i j,
      Tendsto (fun n => expectedStoppedMaxJump (P n) (fun t w => A n t w i j) 1 T
        (diffusionExit (X n) r)) atTop (𝓝 0))
    (hBconv : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {w | ENNReal.ofReal ε ≤ diffusionDiscrepancy (X n)
        (fun t w => B n t w i) (fun x => b x i) T (diffusionExit (X n) r) w}) atTop (𝓝 0))
    (hAconv : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, 0 < T → ∀ i j, ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P n {w | ENNReal.ofReal ε ≤ diffusionDiscrepancy (X n)
        (fun t w => A n t w i j) (fun x => a x i j) T (diffusionExit (X n) r) w}) atTop (𝓝 0))
    (r : ℝ) (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (hf : ContDiff ℝ ∞ f)
    (hfsupp : tsupport f ⊆ Metric.ball 0 r)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (q : Fin k → ℝ≥0) (hq : ∀ i, q i ≤ s)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    Tendsto (fun n => ∫ w,
      (f (stoppedProcess (X n) (diffusionExit (X n) r) t w) -
        f (stoppedProcess (X n) (diffusionExit (X n) r) s w) -
        ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
          (stoppedProcess (X n) (diffusionExit (X n) r) u.toNNReal w)) *
      ∏ i, h i (stoppedProcess (X n) (diffusionExit (X n) r) (q i) w) ∂P n)
      atTop (𝓝 0) := by sorry
