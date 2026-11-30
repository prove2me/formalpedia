-- Prove2me | Theorems.hex_cc.hex_1d.Thm_Kyprianou_Ch04_ito43_rounded_kernel_meas
-- name    : Kyprianou.Ch04.ito43_rounded_kernel_meas
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-26T12:51:47.922801+00:00
-- url     : https://prove2.me/theorems/cc1d6499-b627-57d7-8c61-9ed1e3bb471b
-- title:
--   Measurability of right-rounded kernel errors
-- statement:
--   Measurability of right-rounded kernel errors.
-- source:
--   Kyprianou (2006), Chapter 4, Theorem 4.3.

import Mathlib
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Theorems.hex_2c.hex_a4.Thm_Kyprianou_Ch04_ito43_ceiling_grid_path_limit
import Theorems.hex_ca.hex_49.Thm_Kyprianou_Ch04_ito43_ceiling_grid
import Theorems.hex_f8.hex_ef.Thm_Kyprianou_Ch04_ito43_compact_kernel_bound
open MeasureTheory Filter ProbabilityTheory Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch04.ito43_rounded_kernel_meas {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ)
    (hX : Measurable (fun z : NNReal × Omega => X z.1 z.2))
    (hCad : ∀ w, IsCadlag (fun t => X t w))
    (g : ℝ × ℝ → ℝ)
    (hg : ContinuousOn g (Ici (0 : ℝ) ×ˢ (univ : Set ℝ))) (T : NNReal) (w : Omega) :
    let R : ℕ → ℝ → ℝ := fun n s => (T : ℝ) * (Nat.ceil (s * (n : ℝ) / (T : ℝ)) : ℝ) / (n : ℝ)
    let F : ℝ → ℝ → ℝ := fun s r =>
      |g (s,X (Real.toNNReal s) w) - g (s,X (Real.toNNReal r) w)|
    let μ := volume.restrict (Icc (0 : ℝ) (T : ℝ))
    ∀ n : ℕ, AEStronglyMeasurable (fun s => F s (R n s)) μ := by sorry
