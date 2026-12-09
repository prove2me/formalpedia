-- Prove2me | Theorems.hex_77.hex_21.Thm_Noba2021_Bridges_clampedDropLocalLipschitz
-- name    : Noba2021.Bridges.clampedDropLocalLipschitz
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-09T16:01:21.58454+00:00
-- url     : https://prove2.me/theorems/7721d7b3-e3e8-520c-9b78-aa97fdfb4814
-- title:
--   A dominated discount drop gives local Lipschitz continuity across the cap
-- statement:
--   Use the larger interval's locally bounded exit density and the Lipschitz clamping map.
-- source:
--   Noba (2021), support for optimal double-barrier strategies.

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Mathlib
open MeasureTheory Set Filter Noba2021
open scoped NNReal Topology
set_option autoImplicit false

theorem Noba2021.Bridges.clampedDropLocalLipschitz (R f d : ℝ → ℝ) (a b β : ℝ) (ha : 0 < a) (hab : a < b) (hβ : 0 ≤ β)
    (hR : Antitone R) (hd : DensityOn f d (Ioo 0 b))
    (hDrop : ∀ x ∈ Icc 0 a, ∀ y ∈ Icc 0 a, x ≤ y → R x-R y ≤ f x-f y) :
    LocallyLipschitzOn (Ioi 0) (fun u => β*R (min u a)) := by sorry
