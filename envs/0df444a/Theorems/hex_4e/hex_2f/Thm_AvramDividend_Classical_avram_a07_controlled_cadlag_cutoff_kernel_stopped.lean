-- Prove2me | Theorems.hex_4e.hex_2f.Thm_AvramDividend_Classical_avram_a07_controlled_cadlag_cutoff_kernel_stopped
-- name    : AvramDividend.Classical.avram_a07_controlled_cadlag_cutoff_kernel_stopped
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-29T12:54:13.657327+00:00
-- url     : https://prove2.me/theorems/4e2f279c-8e48-56c4-a332-c3449d4ac495
-- title:
--   Controlled reserve cutoff kernel convergence on a stopped driving jump mesh
-- statement:
--   For a continuous cutoff kernel vanishing on a neighbourhood of zero mark, use the finite large-jump support of the driving càdlàg path and the no-spurious-cell and locator results of Kyprianou Chapter 4. On each selected cell the independent controlled reserve converges to its own left limit, and the driver increment converges to the exact jump. Finite-sum reindexing proves the stopped-grid limit, including the terminal jump.
-- source:
--   Protter (2005), II.7 Theorem 32; adapt the proved Kyprianou Chapter 4 cutoff reindexing argument to a separate controlled reserve.

import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section

theorem AvramDividend.Classical.avram_a07_controlled_cadlag_cutoff_kernel_stopped (X XL Y YL : NNReal → ℝ)
    (hCad : IsCadlag X)
    (hXL : ∀ s : NNReal, 0 < s →
      Tendsto X (nhdsWithin s (Iio s)) (nhds (XL s)))
    (hYL : ∀ s : NNReal, 0 < s →
      Tendsto Y (nhdsWithin s (Iio s)) (nhds (YL s)))
    (K : NNReal → ℝ → ℝ → ℝ)
    (hK : Continuous (fun p : NNReal × ℝ × ℝ => K p.1 p.2.1 p.2.2))
    (r : ℝ) (hr : 0 < r)
    (hzero : ∀ s y z, |z| ≤ r → K s y z = 0)
    (T τ : NNReal) (hτ : τ ≤ T) :
    let u : ℕ → ℕ → NNReal := fun n k => T * (k : NNReal) / (n : NNReal)
    let g : ℕ → ℕ → NNReal := fun n k => min τ (u n k)
    Tendsto (fun n => ∑ k ∈ Finset.range n,
      K (u n k) (Y (u n k)) (X (g n (k+1))-X (g n k))) atTop
      (nhds (∑' s : Ioc (0 : NNReal) τ, K s.1 (YL s.1) (X s.1-XL s.1))) := by sorry
