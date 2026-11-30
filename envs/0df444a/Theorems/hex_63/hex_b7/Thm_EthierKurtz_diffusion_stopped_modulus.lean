-- Prove2me | Theorems.hex_63.hex_b7.Thm_EthierKurtz_diffusion_stopped_modulus
-- name    : EthierKurtz.diffusion_stopped_modulus
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T14:32:11.530797+00:00
-- url     : https://prove2.me/theorems/63b75ef3-a328-4b61-84b3-180c2dc14832
-- title:
--   Localized C-tightness of the stopped diffusion-approximation processes
-- statement:
--   **Localized modulus bound (C-tightness of the stopped processes).** This is the tightness half of the proof of the state-dependent diffusion approximation.
--
--   The setting is the one in Ethier–Kurtz, Chapter 7, Theorem 4.1. Take a continuous symmetric positive-semidefinite matrix field $a$ and a continuous vector field $b$ on $\mathbb R^d$. For each $n$, the càdlàg processes $X_n, B_n$ in $\mathbb R^d$ and the symmetric matrix process $A_n$ (càdlàg entries, positive-semidefinite increments) are defined on $(\Omega_n,\mathcal F_n,P_n)$. Let $\mathcal F^n_t=\sigma(X_n(s),B_n(s),A_n(s):s\le t)$ be their joint natural filtration. With respect to it,
--
--   1. every coordinate of $M_n=X_n-B_n$ is a local martingale;
--   2. every product $M_n^iM_n^j-A_n^{ij}$ is a local martingale.
--
--   For $r>0$ let $\tau_n^r=\inf\{t:|X_n(t)|\ge r\text{ or }|X_n(t-)|\ge r\}$. Assume conditions (4.3)–(4.7) of the source hold for every $r>0$ and $T>0$:
--
--   - the expected supremum of the squared jumps of $X_n$ and $B_n$ on $[0,T\wedge\tau_n^r]$ tends to $0$;
--   - the expected supremum of the jumps of each $A_n^{ij}$ on that interval tends to $0$;
--   - $\sup_{t\le T\wedge\tau_n^r}\bigl|B_n^i(t)-\int_0^t b_i(X_n(s))\,ds\bigr|\to0$ and $\sup_{t\le T\wedge\tau_n^r}\bigl|A_n^{ij}(t)-\int_0^t a_{ij}(X_n(s))\,ds\bigr|\to0$ in probability.
--
--   Write $X_n^r(t)=X_n(t\wedge\tau_n^r)$ for the stopped process. The conclusion is that for every $r>0$, $T\ge0$ and $\varepsilon,\eta>0$ there is $\delta>0$ such that for all sufficiently large $n$
--
--   $$
--   P_n\Bigl(\exists\, s,t\in[0,T],\ |s-t|\le\delta,\ |X_n^r(s)-X_n^r(t)|\ge\varepsilon\Bigr)\le\eta .
--   $$
--
--   In other words, the stopped processes are C-tight: their oscillation over short time windows, jumps included, is uniformly small in probability. This is the relative-compactness step of the source proof, and it shows that every limit point of $\{X_n^r\}$ has continuous paths.
--
--   **Formalization Note** The probability is that of a possibly non-measurable event, read as an outer measure, as in the usual modulus criteria. The stopped process is Mathlib's `stoppedProcess` evaluated at the exit time `diffusionExit (X n) r`.
-- source:
--   Stewart N. Ethier and Thomas G. Kurtz, Markov Processes: Characterization and Convergence, Wiley, 1986, Chapter 7, Section 4, proof of Theorem 4.1 (printed pp. 354-355), conditions (4.1)-(4.7); relative compactness criterion of Chapter 3, Section 10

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

/-- Localized modulus bound (C-tightness of the stopped processes). -/
theorem diffusion_stopped_modulus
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
    (r : ℝ) (hr : 0 < r) (T : ℝ≥0) (ε η : ℝ) (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
      P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
        ε ≤ ‖stoppedProcess (X n) (diffusionExit (X n) r) s w -
          stoppedProcess (X n) (diffusionExit (X n) r) t w‖} ≤ ENNReal.ofReal η := by sorry
