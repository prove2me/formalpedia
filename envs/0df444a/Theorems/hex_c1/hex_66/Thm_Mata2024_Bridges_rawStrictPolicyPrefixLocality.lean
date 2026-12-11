-- Prove2me | Theorems.hex_c1.hex_66.Thm_Mata2024_Bridges_rawStrictPolicyPrefixLocality
-- name    : Mata2024.Bridges.rawStrictPolicyPrefixLocality
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T20:50:57.669384+00:00
-- url     : https://prove2.me/theorems/c1665af3-3180-56fd-a547-f0008682642a
-- title:
--   Raw Strict Policy Prefix Locality
-- statement:
--   Raw Strict Policy Prefix Locality. Exact supporting result for the arbitrary-policy dynamic programming principle.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology
noncomputable section
set_option autoImplicit false

theorem Mata2024.Bridges.rawStrictPolicyPrefixLocality {E : Type} (G : (t : ℝ≥0) → (Iic t→E)→ℝ)
    (X Y : ℝ≥0→E) (T t : ℝ≥0) (ht : t<T)
    (h : ∀ s < T, X s = Y s) :
    let d (n k : ℕ) := (k:ℝ≥0)/(2:ℝ≥0)^n
    let C (n : ℕ) (s : ℝ≥0) := Nat.ceil ((s:ℝ)*(2:ℝ)^n)+1
    (limUnder atTop (fun n => G (d n (C n t)) (fun s => X s.val))) =
      limUnder atTop (fun n => G (d n (C n t)) (fun s => Y s.val)) := by sorry
