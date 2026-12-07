-- Prove2me | Theorems.hex_81.hex_6b.Thm_DesignTest_Supplement_theorem_6_3
-- name    : DesignTest.Supplement.theorem_6_3
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-11-16T09:17:38.5442+00:00
-- url     : https://prove2.me/theorems/816bb3d1-6dac-41d6-a55f-9e70137a69b2
-- title:
--   Theorem 6.3 — Non-adaptive coherent UFPE estimator, uncontrolled access, at most $q$ queries per sample
-- statement:
--   Throughout, $d\ge2$, $t\in\{1,\dots,d\}$ and $\delta_{\mathrm{fail}}\in(0,1/3]$ (standing assumptions of §6), $F_t(\nu)=\|M_t(\nu)\|_2^2$ is the unitary frame potential, and an estimator solves $(t,\varepsilon,\delta_{\mathrm{fail}})$-UFPE on a class of inputs if, for every $\nu$ in the class, its output $\hat F_t$ satisfies $|\hat F_t-F_t(\nu)|\le\varepsilon$ with probability at least $1-\delta_{\mathrm{fail}}$. The small-frame-potential promise (125) is $F_t(\nu)\le t!+\gamma$.
--
--   There is a universal constant $C>0$ such that, for every integer $q\ge t$, a non-adaptive coherent estimator in the uncontrolled unitary access model with at most $m$ samples and at most $q$ queries to each sampled unitary solves UFPE under either condition:
--
--   1. without a promise, for $\varepsilon\in(0,d^{2t}]$, whenever $m\ge Cd^{4t}\varepsilon^{-2}\log(1/\delta_{\mathrm{fail}})$ (131);
--   2. under the promise (125), for $\gamma\in(0,d^{2t}-t!]$ and $\varepsilon\in(0,t!+\gamma]$, whenever
--   $$m\ge C\Big[1+\frac{d^t}{\varepsilon^2}\Big(\frac\gamma{\binom dt}+\gamma^{3/2}\Big)+\frac{d^t\sqrt{t!+\gamma}}\varepsilon+\frac{td^{2t}}{q\varepsilon}\Big]\log\frac1{\delta_{\mathrm{fail}}}\qquad(132).$$
--
--   In each case the conditions on $m$ and $q$ are met by the same estimator.
--
--   Differences from the source:
--   - encoding: O(·) / Ω(·) with universal implicit constants → ∃ C > 0 chosen before every other parameter; reason: the theorem states the constants are universal
--   - encoding: d ≥ 2, t ∈ [d], δ_fail ∈ (0, 1/3] stated once for §6 (p.76) → explicit hypotheses of the theorem; reason: standing assumptions of the section
--   - encoding: algorithms with internal randomness and quantum measurements → RandProc: arbitrary measurable seed space, finite-outcome measurements, output function of seed and transcript; reason: a continuous-outcome measurement in finite dimension is a randomization of finite-outcome ones plus post-processing (Chiribella–D'Ariano–Schlingemann 2007); finite-dimensional strategies have finite-outcome classical control
-- source:
--   Kawachi–Nakata–Takeuchi, Testing State and Unitary Designs, STOC 2027 submission (sha256 e2f0a429…), Theorem 6.3, p.81 (PDF p.84)

import Mathlib
import Definitions.hex_41.hex_3e.Def_DesignTest_Supplement_UNAC

set_option autoImplicit false

namespace DesignTest.Supplement

open MeasureTheory RandomGateDesign.MasterBound

/-- **Theorem 6.3** (Non-adaptive coherent estimators for UFPE in the uncontrolled unitary access model).
A. Kawachi, Y. Nakata, Y. Takeuchi, *Testing State and Unitary Designs*, STOC 2027 submission (sha256 e2f0a429…), Theorem 6.3, eqs. (131)–(132), p.81.

Let `δ_fail ∈ (0, 1/3]`. There is a universal constant `C > 0` such that, for any integer `q ≥ t`, a
non-adaptive coherent estimator in the uncontrolled unitary access model solves `(t, ε, δ_fail)`-UFPE using at
most `m` independent samples and at most `q` queries to each sampled unitary under either condition:
1. without a promise, for `ε ∈ (0, d^{2t}]`, it suffices that `m ≥ C d^{4t}/ε² · log(1/δ_fail)` (131);
2. under the promise (125), for `γ ∈ (0, d^{2t} − t!]` and `ε ∈ (0, t! + γ]`, it suffices that
`m ≥ C[1 + d^t/ε² (γ/C(d,t) + γ^{3/2}) + d^t √(t! + γ)/ε + t d^{2t}/(q ε)] log(1/δ_fail)` (132).
In each case the conditions on `m` and `q` are satisfied by the same estimator.

**Formalization Note.** Standing assumptions of §6 (p.76): `d ≥ 2`, `t ∈ [d] = {1, …, d}`, `δ_fail ∈ (0, 1/3]`. `F_t(ν)` is `unitaryFP ν t`;
the small-frame-potential promise (125) is `F_t(ν) ≤ t! + γ`. An estimator "solves" the problem on a class of
inputs if, for every probability measure `ν` in the class, its output `F̂` satisfies `|F̂ − F_t(ν)| ≤ ε` with
probability at least `1 − δ_fail`. \"It suffices\" is: for every `m` meeting the bound there is an estimator (`UNACProc d m q w K`, `q` query
slots per sample) meeting both resource bounds. `C` is chosen before `d`, `t`, `δ_fail`, `q`. -/
theorem theorem_6_3 :
    ∃ C : ℝ, 0 < C ∧ ∀ d t : ℕ, 2 ≤ d → 1 ≤ t → t ≤ d → ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 3 → ∀ q : ℕ, t ≤ q →
      (∀ ε : ℝ, 0 < ε → ε ≤ (d : ℝ) ^ (2 * t) → ∀ m : ℕ,
        C * (d : ℝ) ^ (4 * t) / ε ^ 2 * Real.log (1 / δ) ≤ (m : ℝ) →
        ∃ (w K : ℕ) (T : UNACProc d m q w K),
          ∀ (ν : Measure (U d)) [IsProbabilityMeasure ν], 1 - δ ≤ T.successProb ν (unitaryFP ν t) ε) ∧
      (∀ γ ε : ℝ, 0 < γ → γ ≤ (d : ℝ) ^ (2 * t) - (Nat.factorial t : ℝ) → 0 < ε → ε ≤ (Nat.factorial t : ℝ) + γ → ∀ m : ℕ,
        C * (1 + (d : ℝ) ^ t / ε ^ 2 * (γ / (Nat.choose d t : ℝ) + γ ^ ((3 : ℝ) / 2)) +
          (d : ℝ) ^ t * Real.sqrt ((Nat.factorial t : ℝ) + γ) / ε + (t : ℝ) * (d : ℝ) ^ (2 * t) / ((q : ℝ) * ε)) *
          Real.log (1 / δ) ≤ (m : ℝ) →
        ∃ (w K : ℕ) (T : UNACProc d m q w K),
          ∀ (ν : Measure (U d)) [IsProbabilityMeasure ν], unitaryFP ν t ≤ (Nat.factorial t : ℝ) + γ → 1 - δ ≤ T.successProb ν (unitaryFP ν t) ε) := by sorry

end DesignTest.Supplement
