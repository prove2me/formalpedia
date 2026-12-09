-- Prove2me | Theorems.hex_4e.hex_e2.Thm_Noba2021_main_results
-- name    : Noba2021.main_results
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T07:37:49.498852+00:00
-- url     : https://prove2.me/theorems/4ee2611f-b7d6-5e8b-9bcc-b3839e89c4ae
-- title:
--   Cumulative results of Noba (2021)
-- statement:
--   The following 25 mathematical assertions hold jointly, each quantified under its own stated assumptions. The model, barrier selection, value functions and generator have the meanings given in the double-barrier model.
--
--   **Assumption 2.1: finite first moment and path variation.** Let $X$ have the specified Lévy triplet. The unit-time absolute first moment is finite exactly when the absolute first moment of jumps of magnitude at least one is finite. Paths have locally bounded variation almost surely exactly when the Gaussian variance is zero and the first absolute moment of small jumps is finite.
--
--   **Remark 2.2: regularity of the exit transforms.** For positive discount and upper barrier, the discounted upper-exit transform is increasing in initial reserve and the lower-exit transform decreasing. Both are continuous relative to the closed reserve interval almost everywhere. In unbounded variation both are continuous on the entire interval.
--
--   **Remark 2.4: generator integrability.** For a continuous function with at most linear growth and locally bounded first density on positive reserves, and with the additional locally bounded second density and continuous first derivative in unbounded variation, the compensated generator jump integrand is absolutely integrable at every positive reserve.
--
--   **Remark 2.5: continuity of the jump integral.** The uncompensated jump integral in bounded variation and the compensated jump integral in unbounded variation are continuous on positive reserves under the indicated linear-growth and density assumptions.
--
--   **Section 3: double-reflection existence and uniqueness.** For every positive upper barrier, and also at zero in bounded variation, the chosen pair of adapted right-continuous nondecreasing regulators solves the double-reflection problem. Any other solution agrees at all times almost surely.
--
--   **Support: finite expected compact-horizon extrema.** For a nonmonotone Lévy process with finite unit-time absolute first moment, the supremum of absolute reserve increments over each compact time interval is integrable.
--
--   **Lemma 3.2: finite positive-barrier values.** For every real initial reserve and positive upper barrier, both expected discounted regulators are finite, and the double-barrier policy is admissible.
--
--   **Lemma 3.3: zero-barrier finite values.** For bounded-variation paths, both expected discounted regulators of the zero-barrier policy are finite for every real initial reserve, and the policy is admissible.
--
--   **Remark 3.4: infinite first-moment obstructions.** For any eligible finite barrier, an infinite absolute first moment of large negative jumps forces infinite expected discounted injection cost; an infinite first moment of large positive jumps forces infinite expected discounted dividends.
--
--   **Section 4: existence of the candidate barrier.** The candidate is the infimum of positive levels for which the discounted lower passage transform from the upper reflected boundary, multiplied by the injection cost, is at most one. The set is nonempty and bounded below; the candidate is nonnegative and eligible. Above the candidate the transform satisfies the inequality and below it the reverse strict inequality. The transform decreases to zero at infinity. In unbounded variation the candidate is positive and satisfies the equality.
--
--   **Appendix A: comparison of distinct upper barriers.** For two eligible barriers with the same input and initial reserve, the larger-barrier controlled reserve exceeds the smaller-barrier reserve by between zero and the difference in barriers. The differences of the smaller minus larger dividend and injection regulators are nondecreasing.
--
--   **Lemma 4.2: right derivatives in barrier.** At every positive barrier, the right derivatives of expected dividends and injections with respect to the barrier are respectively minus the discounted first upper payment transform divided by one minus the cycle discount product, and that same derivative multiplied by the discounted lower passage transform. The denominator is strictly positive.
--
--   **Lemma 4.3: zero-barrier limit.** In bounded variation, expected discounted dividends and expected discounted injections converge to their zero-barrier values as positive barriers decrease to zero. Consequently the net value converges for every injection cost.
--
--   **Lemma 4.1: optimisation among barriers.** The selected candidate barrier maximises expected net dividends among all eligible double-barrier policies, for each real initial reserve.
--
--   **Appendix C: comparison of initial reserves.** At a fixed positive barrier, increasing the initial reserve by a nonnegative amount while staying within the barriers increases the dividend regulator and decreases the injection regulator by nondecreasing amounts bounded by that initial perturbation. The reserve difference is also between zero and the perturbation.
--
--   **Lemma 5.3: density in initial reserve.** For every positive barrier the net value is locally absolutely continuous in initial reserve, and its density on the open reserve interval is the discounted upper exit transform plus the injection cost multiplied by the discounted lower exit transform.
--
--   **Lemma 5.4: continuity and affine extensions.** Every eligible barrier value is continuous on the real line. Above the barrier it is the boundary value plus the excess reserve; below zero it is the value at zero plus the injection cost multiplied by the initial reserve.
--
--   **Lemma 5.5: concavity and slope bounds.** The selected barrier value has incremental slopes between one and the injection cost, is concave on positive reserves, and in unbounded variation has derivative one at the upper barrier.
--
--   **Lemma 5.6: selected value regularity.** The selected value has a locally bounded first density and linear growth, and in unbounded variation a continuous first derivative with locally bounded second density. The first density lies between one and the injection cost at positive reserves, and above and at the upper barrier the chosen first and second densities are one and zero.
--
--   **Lemma 5.7: harmonicity inside the selected barrier.** For the selected barrier there are representatives of the first and second densities with the regularity and slope properties above, such that the compensated generator is well defined and the discounted generator is zero throughout the open reserve interval.
--
--   **Lemma 5.8: generator inequality above the barrier.** The selected value admits the same regularity and density representatives satisfying harmonicity inside the reserve interval and a nonpositive discounted generator at every positive reserve at or above the candidate barrier.
--
--   **Appendix B: finite-horizon verification bound.** Every admissible policy satisfies the finite-horizon expected discounted net payment upper bound, including the lower bound on the discounted continuation value given by the test function at zero.
--
--   **Proposition 5.2: stochastic verification.** A continuous test function of the specified density regularity and linear growth, with incremental slopes between one and the injection cost and nonpositive discounted generator at every positive reserve, majorises the optimal bail-out value at every nonnegative initial reserve.
--
--   **Theorem 5.1: optimality of double-barrier strategy.** Under the paper's nonmonotone finite-first-moment and exit-density assumptions, the selected double-barrier strategy is admissible and achieves the optimal value over all admissible dividend and injection policies for every real initial reserve.
--
--   **Section 6: exit-transform differentiability with finite one-sided activity.** For an unbounded-variation Lévy process with finite activity on at least one jump side, the two discounted exit transforms are continuously differentiable inside each positive reserve interval, and satisfy the density regularity assumption of the paper.
-- source:
--   Noba (2021), arXiv:1908.05906, Sections 2–6 and Appendices A–C.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

namespace Noba2021

theorem main_results :
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F),
    ((Integrable (M.X 1) P ↔ (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂M.ν) < ⊤) ∧
    (BV M ↔ ∀ᵐ ω ∂P, LocallyBoundedVariationOn (fun t => M.X t ω) univ))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (a : ℝ) (ha : 0 < a),
    (Monotone (phiUp M q a) ∧ Antitone (phiDown M q a) ∧
    (∀ᵐ x ∂volume.restrict (Icc 0 a), ContinuousWithinAt (phiUp M q a) (Icc 0 a) x ∧ ContinuousWithinAt (phiDown M q a) (Icc 0 a) x) ∧
    (¬ BV M → ContinuousOn (phiUp M q a) (Icc 0 a) ∧ ContinuousOn (phiDown M q a) (Icc 0 a)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (f d e : ℝ → ℝ) (h : Cline1 f d) (h2 : ¬ BV M → Cline2 f d e),
    (∀ x > 0, Integrable (jumpIntegrand f d x) M.ν)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (f d e : ℝ → ℝ) (h : Cline1 f d) (h2 : ¬ BV M → Cline2 f d e),
    ((BV M → ContinuousOn (fun x => ∫ z, f (x+z)-f x ∂M.ν) (Ioi 0)) ∧
    (¬ BV M → ContinuousOn (fun x => ∫ z, jumpIntegrand f d x z ∂M.ν) (Ioi 0)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (a x : ℝ) (ha : Eligible M a),
    (IsBarrier M a x (barrier M a x) ∧
    ∀ π : Policy Ω, IsBarrier M a x π →
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, π.L t ω = (barrier M a x).L t ω ∧ π.R t ω = (barrier M a x).R t ω)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M),
    (∀ T : ℝ≥0, Integrable (fun ω => LevyExtrema.SBA.runSup (fun t => |M.X t ω|) T) P)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (a x : ℝ) (ha : 0 < a),
    (Admissible M q x (barrier M a x) ∧ dividendNPV P q (barrier M a x) < ⊤ ∧ injectionNPV P q (barrier M a x) < ⊤)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (x : ℝ) (hbv : BV M),
    (Admissible M q x (barrier M 0 x) ∧ dividendNPV P q (barrier M 0 x) < ⊤ ∧ injectionNPV P q (barrier M 0 x) < ⊤)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (q : ℝ) (hq : 0 < q) (a x : ℝ) (ha : Eligible M a),
    (((∫⁻ z in Iic (-1 : ℝ), ENNReal.ofReal (-z) ∂M.ν) = ⊤ → injectionNPV P q (barrier M a x) = ⊤) ∧
    ((∫⁻ z in Ici (1 : ℝ), ENNReal.ofReal z ∂M.ν) = ⊤ → dividendNPV P q (barrier M a x) = ⊤))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (let a := candidate M q β;
    let S := {b : ℝ | 0 < b ∧ β * nu M q b ≤ 1};
    S.Nonempty ∧ BddBelow S ∧ 0 ≤ a ∧ Eligible M a ∧
    (∀ b > 0, b < a → 1 < β * nu M q b) ∧
    (∀ b > a, β * nu M q b ≤ 1) ∧
    AntitoneOn (nu M q) (Ioi 0) ∧ Tendsto (nu M q) atTop (𝓝 0) ∧
    (¬ BV M → 0 < a ∧ β * nu M q a = 1))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (a b x : ℝ) (ha : Eligible M a) (hab : a < b),
    (let π := barrier M a x;
    let ρ := barrier M b x;
    ∀ᵐ ω ∂P,
      Monotone (fun t => π.L t ω - ρ.L t ω) ∧
      Monotone (fun t => π.R t ω - ρ.R t ω) ∧
      ∀ t : ℝ≥0, 0 ≤ reserve M x ρ t ω - reserve M x π t ω ∧
        reserve M x ρ t ω - reserve M x π t ω ≤ b-a)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (x a : ℝ) (ha : 0 < a),
    (let den := 1 - nu M q a * nuX M q 0 a;
    0 < den ∧
    Tendsto (fun ε : ℝ => (VL M q x (a+ε)-VL M q x a)/ε) (𝓝[>] 0) (𝓝 (-nuX M q x a / den)) ∧
    Tendsto (fun ε : ℝ => (VR M q x (a+ε)-VR M q x a)/ε) (𝓝[>] 0) (𝓝 (-nuX M q x a * nu M q a / den)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (x : ℝ) (hbv : BV M),
    (Tendsto (VL M q x) (𝓝[>] 0) (𝓝 (VL M q x 0)) ∧
    Tendsto (VR M q x) (𝓝[>] 0) (𝓝 (VR M q x 0)))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (∀ x : ℝ, ∀ a : ℝ, Eligible M a → v M q β a x ≤ v M q β (candidate M q β) x)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (a x ε : ℝ) (ha : 0 < a) (hx : 0 ≤ x) (he : 0 ≤ ε) (hxe : x+ε ≤ a),
    (let π := barrier M a x;
    let ρ := barrier M a (x+ε);
    ∀ᵐ ω ∂P,
      Monotone (fun t => ρ.L t ω - π.L t ω) ∧ Monotone (fun t => π.R t ω - ρ.R t ω) ∧
      ∀ t : ℝ≥0, ρ.L t ω - π.L t ω ∈ Icc 0 ε ∧ π.R t ω - ρ.R t ω ∈ Icc 0 ε ∧
        reserve M (x+ε) ρ t ω - reserve M x π t ω ∈ Icc 0 ε)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β a : ℝ) (ha : 0 < a),
    (∀ x ∈ Ioo 0 a, ∀ y ∈ Ioo 0 a, x ≤ y →
      v M q β a y - v M q β a x =
        ∫ u in x..y, phiUp M q a u + β * phiDown M q a u)) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β a : ℝ) (ha : Eligible M a),
    (Continuous (v M q β a) ∧
    (∀ x ≥ a, v M q β a x = v M q β a a + x-a) ∧
    (∀ x ≤ 0, v M q β a x = v M q β a 0 + β*x))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (let a := candidate M q β;
    Slopes (v M q β a) β ∧ ConcaveOn ℝ (Ioi 0) (v M q β a) ∧
    (¬ BV M → HasDerivAt (v M q β a) 1 a))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (∃ d e : ℝ → ℝ, Cline1 (v M q β (candidate M q β)) d ∧
    (¬ BV M → Cline2 (v M q β (candidate M q β)) d e) ∧
    (∀ x > 0, 1 ≤ d x ∧ d x ≤ β) ∧
    (∀ x ≥ candidate M q β, d x = 1 ∧ e x = 0))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (let a := candidate M q β;
    let w := v M q β a;
    ∃ d e : ℝ → ℝ, Cline1 w d ∧ (¬ BV M → Cline2 w d e) ∧
      (∀ x > 0, 1 ≤ d x ∧ d x ≤ β) ∧
      (∀ x ≥ a, d x = 1 ∧ e x = 0) ∧
      (∀ x ∈ Ioo 0 a, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x = 0))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (let a := candidate M q β;
    let w := v M q β a;
    ∃ d e : ℝ → ℝ, Cline1 w d ∧ (¬ BV M → Cline2 w d e) ∧
      (∀ x > 0, 1 ≤ d x ∧ d x ≤ β ∧ Integrable (jumpIntegrand w d x) M.ν) ∧
      (∀ x ≥ a, d x = 1 ∧ e x = 0) ∧
      (∀ x ∈ Ioo 0 a, generator M w d e x - q*w x = 0) ∧
      (∀ x > 0, a ≤ x → generator M w d e x - q*w x ≤ 0))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β : ℝ) (hβ : 1 < β) (w d e : ℝ → ℝ) (h : Cline1 w d) (h2 : ¬ BV M → Cline2 w d e) (hs : Slopes w β) (hg : ∀ x > 0, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x ≤ 0) (x : ℝ) (π : Policy Ω) (hp : Admissible M q x π) (T : ℝ≥0),
    (let L := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => π.L s ω)) ∂P;
    let R := ∫⁻ ω, ∫⁻ t in Icc 0 (T : ℝ), ENNReal.ofReal (Real.exp (-q*t)) ∂(pathMeasure (fun s => π.R s ω)) ∂P;
    (L : EReal) - (β : EReal)*(R : EReal) + ((Real.exp (-q*(T : ℝ))*w 0 : ℝ) : EReal) ≤ (w x : EReal))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (β : ℝ) (hβ : 1 < β) (w d e : ℝ → ℝ) (h : Cline1 w d) (h2 : ¬ BV M → Cline2 w d e) (hs : Slopes w β) (hg : ∀ x > 0, Integrable (jumpIntegrand w d x) M.ν ∧ generator M w d e x - q*w x ≤ 0),
    (∀ x ≥ 0, optimalValue M q β x ≤ (w x : EReal))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β),
    (let a := candidate M q β;
    Eligible M a ∧ ∀ x : ℝ,
      Admissible M q x (barrier M a x) ∧
      value P q β (barrier M a x) = (v M q β a x : EReal) ∧
      optimalValue M q β x = value P q β (barrier M a x))) ∧
  (∀ {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (hM : Base M) (q : ℝ) (hq : 0 < q) (hbv : ¬ BV M) (hfinite : M.ν (Ioi 0) < ⊤ ∨ M.ν (Iio 0) < ⊤),
    (∀ a > 0, ContDiffOn ℝ 1 (phiUp M q a) (Ioo 0 a) ∧ ContDiffOn ℝ 1 (phiDown M q a) (Ioo 0 a) ∧ ExitRegular M q)) := by
  sorry

end Noba2021
