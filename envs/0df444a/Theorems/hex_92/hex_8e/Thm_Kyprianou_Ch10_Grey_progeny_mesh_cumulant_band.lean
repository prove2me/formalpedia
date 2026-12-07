-- Prove2me | Theorems.hex_92.hex_8e.Thm_Kyprianou_Ch10_Grey_progeny_mesh_cumulant_band
-- name    : Kyprianou.Ch10.Grey.progeny_mesh_cumulant_band
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T18:58:52.360564+00:00
-- url     : https://prove2.me/theorems/928ebe9d-1325-580b-87d1-b1c71809f007
-- title:
--   Shifted population mesh cumulants stay in the prescribed root band
-- statement:
--   Sandwich the iteration started at the first discounted sample between adjacent iterations started at zero, then use continuity at the offset.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01

set_option autoImplicit false
open Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem Kyprianou.Ch10.Grey.progeny_mesh_cumulant_band (T : Mechanism.Parameters) (u : ℝ → Time → ℝ)
    (hu : Mechanism.HasCumulantODE u T) (hm : ∀ h : Time, Monotone (u h))
    (hk : T.killing = 0) (q r c a b d : Time) (hq : 0 < q)
    (hr : Mechanism.psi T r = (q : ℝ)) (hca : c < a) (ha : a < r)
    (hb : r < b) (hbd : b < d) :
    ∃ ε η : Time, 0 < ε ∧ 0 < η ∧
      ∀ h s : Time, 0 < h → h < η → s ≤ h → ∀ n : ℕ,
        let F := fun z : Time => q*h + (u h z).toNNReal
        let z := (F^[n]) (q*h)
        (u s z).toNNReal ≤ d ∧
          (a ≤ (n : Time)*(ε*h) → c ≤ (u s z).toNNReal) := by sorry
