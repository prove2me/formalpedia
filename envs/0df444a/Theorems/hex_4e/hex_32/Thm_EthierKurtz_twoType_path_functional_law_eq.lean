-- Prove2me | Theorems.hex_4e.hex_32.Thm_EthierKurtz_twoType_path_functional_law_eq
-- name    : EthierKurtz.twoType_path_functional_law_eq
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-27T11:42:44.726534+00:00
-- url     : https://prove2.me/theorems/4e329dfd-ebc6-511e-b8d9-4b46505f9510
-- title:
--   Equal finite-dimensional laws transfer to scaled path functionals
-- statement:
--   Let $Z$ on $(\Omega,P)$ and $Z^\prime$ on $(\Omega^\prime,P^\prime)$ be jointly measurable $\mathbb N^2$-valued processes with càdlàg paths and the same finite-dimensional distributions. Fix $\nu,\mu\in\mathbb R^2$, $\eta\in\mathbb R$ and $n\in\mathbb N$, put $N=n+1$, and define the scaled modes
--
--   $$
--   X(t)=\frac{\nu\cdot Z(Nt)}{N},\qquad Y(t)=\frac{\mu\cdot Z(Nt)}{N},\qquad W(t)=Y(t)+\int_0^t N\eta\,Y(s)\,ds,
--   $$
--
--   and similarly $X^\prime,Y^\prime,W^\prime$ from $Z^\prime$. Then
--
--   1. the path $t\mapsto(X(t),W(t))$ has the same law as $t\mapsto(X^\prime(t),W^\prime(t))$ (on the product $\sigma$-algebra of $\mathbb R^2$-valued paths);
--   2. for all $T\ge0$ and $\varepsilon\in\mathbb R$, $P\{\exists t\le T:\ \varepsilon<|Y(t)-Y(0)e^{-N\eta t}|\}=P^\prime\{\exists t\le T:\ \varepsilon<|Y^\prime(t)-Y^\prime(0)e^{-N\eta t}|\}$;
--   3. for all $t_1,t_2\ge0$ and bounded continuous $f$, $E\,f\big(\int_{t_1}^{t_2}N\eta Y(s)\,ds\big)=E^\prime f\big(\int_{t_1}^{t_2}N\eta Y^\prime(s)\,ds\big)$.
--
--   These functionals involve uncountably many time coordinates; the statement records that for càdlàg paths they are nevertheless determined by the finite-dimensional distributions, which is needed to pass from one realization of the branching process to another.
-- source:
--   Ethier & Kurtz, Markov Processes: Characterization and Convergence (Wiley 1986), https://doi.org/10.1002/9780470316658, Ch. 9 §2 Thm 2.1 (pp. 392–393): the functionals (2.4)–(2.7) of the scaled two-type process.

import Definitions.hex_34.hex_f7.Def_EthierKurtz_HasCadlagPaths
import Definitions.hex_74.hex_b8.Def_EthierKurtz_twoTypeMode

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology BigOperators ContDiff

namespace EthierKurtz
/-- Two jointly measurable càdlàg count processes with the same finite-dimensional
distributions induce the same law of the scaled slow/compensated-fast path, the same
probabilities of fast-mode deviation events, and the same expectations of bounded continuous
functions of the integrated fast-mode drift. -/
theorem twoType_path_functional_law_eq
    {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (P : Measure Ω) [IsProbabilityMeasure P] (P' : Measure Ω') [IsProbabilityMeasure P']
    (Z : ℝ≥0 → Ω → ℕ × ℕ) (Z' : ℝ≥0 → Ω' → ℕ × ℕ)
    (hZm : Measurable (fun p : ℝ≥0 × Ω => Z p.1 p.2))
    (hZ'm : Measurable (fun p : ℝ≥0 × Ω' => Z' p.1 p.2))
    (hZc : HasCadlagPaths Z) (hZ'c : HasCadlagPaths Z')
    (hfdd : ∀ (k : ℕ) (t : Fin k → ℝ≥0),
      Measure.map (fun w i => Z (t i) w) P = Measure.map (fun w i => Z' (t i) w) P')
    (ν μ : Fin 2 → ℝ) (η : ℝ) (n : ℕ) :
    let L := fun (Z : ℝ≥0 → Ω → ℕ × ℕ) (t : ℝ≥0) (w : Ω) =>
      twoTypeMode ν n Z t w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (twoTypeMode μ n Z t w +
        ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    let L' := fun (Z : ℝ≥0 → Ω' → ℕ × ℕ) (t : ℝ≥0) (w : Ω') =>
      twoTypeMode ν n Z t w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      (twoTypeMode μ n Z t w +
        ∫ s in (0 : ℝ)..(t : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w) •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    Measure.map (fun w t => L Z t w) P = Measure.map (fun w t => L' Z' t w) P' ∧
    (∀ (T : ℝ≥0) (ε : ℝ), P {w | ∃ t : ℝ≥0, t ≤ T ∧
        ε < |twoTypeMode μ n Z t w - twoTypeMode μ n Z 0 w *
          Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|} =
      P' {w | ∃ t : ℝ≥0, t ≤ T ∧
        ε < |twoTypeMode μ n Z' t w - twoTypeMode μ n Z' 0 w *
          Real.exp (-(n + 1 : ℕ) * η * (t : ℝ))|}) ∧
    (∀ (t₁ t₂ : ℝ≥0) (f : BoundedContinuousFunction ℝ ℝ),
      ∫ w, f (∫ s in (t₁ : ℝ)..(t₂ : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z s.toNNReal w) ∂P =
      ∫ w, f (∫ s in (t₁ : ℝ)..(t₂ : ℝ), (n + 1 : ℕ) * η * twoTypeMode μ n Z' s.toNNReal w) ∂P') := by sorry
