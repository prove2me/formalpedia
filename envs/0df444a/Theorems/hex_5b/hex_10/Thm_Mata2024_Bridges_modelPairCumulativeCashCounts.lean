-- Prove2me | Theorems.hex_5b.hex_10.Thm_Mata2024_Bridges_modelPairCumulativeCashCounts
-- name    : Mata2024.Bridges.modelPairCumulativeCashCounts
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:45:28.131207+00:00
-- url     : https://prove2.me/theorems/5b100c2c-86b3-5174-a299-060d2296dc01
-- title:
--   modelPairCumulativeCashCounts
-- statement:
--   Apply the pathwise count squeeze to the actual paired barriers.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function Noba2021
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.modelPairCumulativeCashCounts {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (M : Noba2021.Model P F)
    (q x a b : ℝ) (hq : 0<q) (ha : 0<a) (hab : a<b)
    (A B C D : ℕ→Ω→WithTop ℝ≥0)
    (hA0 : A 0 = firstAbove (lower M x) a)
    (hC0 : C 0 = firstAbove (lower M x) b)
    (hCycle : ∀ (u : ℝ) (U V : ℕ→Ω→WithTop ℝ≥0), (u=a ∧ U=A ∧ V=B) ∨ (u=b ∧ U=C ∧ V=D) →
      let E (p : ℝ≥0→ℝ) := firstAbove (fun t (_ : Unit) => LevyExtrema.SBA.runSup p t-p t) u ()
      ∀ n, (∀ ω, U n ω=⊤ → V n ω=⊤) ∧ (∀ ω, V n ω=⊤ → U (n+1) ω=⊤) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, U n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := E (fun v => M.X (s+v) ω-M.X s ω)
          (V n ω:ℝ≥0∞)=(s:ℝ≥0∞)+L) ∧
        (∀ᵐ ω ∂P, ∀ s : ℝ≥0, V n ω=(s:WithTop ℝ≥0) →
          let L : ℝ≥0∞ := E (fun v => -(M.X (s+v) ω-M.X s ω))
          (U (n+1) ω:ℝ≥0∞)=(s:ℝ≥0∞)+L))
    (hAF : ∀ᵐ ω ∂P, (∀ n, A n ω ≤ B n ω ∧ B n ω ≤ A (n+1) ω) ∧
      ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < A n ω ∧ (t:WithTop ℝ≥0) < B n ω)
    (hCF : ∀ᵐ ω ∂P, (∀ n, C n ω ≤ D n ω ∧ D n ω ≤ C (n+1) ω) ∧
      ∀ t : ℝ≥0, ∃ N : ℕ, ∀ n ≥ N, (t:WithTop ℝ≥0) < C n ω ∧ (t:WithTop ℝ≥0) < D n ω) :
    let π := barrier M a x
    let ρ := barrier M b x
    let ε := b-a
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ((∑' n, if C n ω ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal ((π.L t ω-ρ.L t ω)/ε) ∧
        ENNReal.ofReal ((π.L t ω-ρ.L t ω)/ε) ≤ ∑' n, if A n ω ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ∧
      ((∑' n, if D n ω ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) ≤ ENNReal.ofReal ((π.R t ω-ρ.R t ω)/ε) ∧
        ENNReal.ofReal ((π.R t ω-ρ.R t ω)/ε) ≤ ∑' n, if B n ω ≤ (t:WithTop ℝ≥0) then (1:ℝ≥0∞) else 0) := by sorry
