-- Prove2me | Theorems.hex_49.hex_d4.Thm_Mata2024_Bridges_modelBarrierWidthReserveL1
-- name    : Mata2024.Bridges.modelBarrierWidthReserveL1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:49:02.927716+00:00
-- url     : https://prove2.me/theorems/49d4e81b-b525-5e7f-93d6-4e8e757cd2b5
-- title:
--   modelBarrierWidthReserveL1
-- statement:
--   The normalized reserve perturbation converges in L¹ to the true upper-episode indicator.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false
noncomputable section
open scoped Classical

theorem Mata2024.Bridges.modelBarrierWidthReserveL1 {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Model P F)
    (q x b : ℝ) (hq : 0<q) (hb : 0<b)
    (Uall Dall : ℝ→ℕ→Ω→WithTop ℝ≥0)
    (hClocks : ∀ a > 0,
      let A (p : ℝ≥0 → ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) a ()
      let D0 := 1-nu M q a*nuX M q 0 a
      let U := Uall a
      let D := Dall a;
        (∀ n, IsStoppingTime F (U n) ∧ IsStoppingTime F (D n)) ∧ U 0 = firstAbove (lower M x) a ∧
        (∀ n, (∀ ω, U n ω = ⊤ → D n ω = ⊤) ∧ (∀ ω, D n ω = ⊤ → U (n+1) ω = ⊤) ∧
          (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω = (s:WithTop ℝ≥0) →
            let L : ℝ≥0∞ := A (fun u => M.X (s+u) ω-M.X s ω)
            (D n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
          (∀ᵐ ω ∂P, ∀ s : ℝ≥0, D n ω = (s:WithTop ℝ≥0) →
            let L : ℝ≥0∞ := A (fun u => -(M.X (s+u) ω-M.X s ω))
            (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L)) ∧
        Summable (fun n => ∫ ω, disc q (U n ω) ∂P) ∧
        Summable (fun n => ∫ ω, disc q (D n ω) ∂P) ∧
        (∑' n, ∫ ω, disc q (U n ω) ∂P) = nuX M q x a / D0 ∧
        (∑' n, ∫ ω, disc q (D n ω) ∂P) = nuX M q x a * nu M q a / D0 ∧
        (∀ᵐ ω ∂P, (∀ n, U n ω ≤ D n ω ∧ D n ω ≤ U (n+1) ω) ∧
          ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N,
            (t:WithTop ℝ≥0) < U n ω ∧ (t:WithTop ℝ≥0) < D n ω))
    (L R : ℝ→Ω×ℝ→ℝ) (hmL : ∀ a,Measurable (L a)) (hmR : ∀ a,Measurable (R a))
    (hLR : ∀ a > 0, ∀ᵐ ω ∂P, ∀ t,
      L a (ω,t)=(barrier M a x).L t.toNNReal ω ∧ R a (ω,t)=(barrier M a x).R t.toNNReal ω) :
    let S (n : ℕ) : Set (Ω×ℝ) := {z | Uall b n z.1≤(z.2.toNNReal:WithTop ℝ≥0) ∧
      (z.2.toNNReal:WithTop ℝ≥0)<Dall b n z.1}
    let m (z : Ω×ℝ) : ℝ := (⋃ n,S n).indicator 1 z
    let V (a : ℝ) (z : Ω×ℝ) := - L a z + R a z
    Tendsto (fun ε : ℝ => ∫ z, |(V (b+ε) z-V b z)/ε-m z| ∂P.prod (expMeasure q))
      (𝓝[>]0) (𝓝 0) := by sorry
