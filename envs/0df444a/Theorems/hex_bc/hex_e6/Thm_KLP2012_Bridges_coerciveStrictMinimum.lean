-- Prove2me | Theorems.hex_bc.hex_e6.Thm_KLP2012_Bridges_coerciveStrictMinimum
-- name    : KLP2012.Bridges.coerciveStrictMinimum
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-13T16:19:38.039475+00:00
-- url     : https://prove2.me/theorems/bce62807-f3a9-5ffb-8e46-709a800e6f7a
-- title:
--   A continuous strict convex coercive profile on the nonnegative ray has a unique minimum
-- statement:
--   A continuous strict convex coercive profile on the nonnegative ray has a unique minimum.
-- source:
--   Kyprianou, Loeffen and Pérez (2012), https://arxiv.org/abs/1008.2363

import Mathlib
open Set Filter
open scoped Topology
noncomputable section

theorem KLP2012.Bridges.coerciveStrictMinimum (H : ℝ → ℝ) (hC : ContinuousOn H (Ici 0))
    (hS : StrictConvexOn ℝ (Ici 0) H) (hT : Tendsto H atTop atTop) :
    let S : Set ℝ := {b | 0≤b ∧ ∀ x≥0,H b≤H x}
    IsGreatest S (sSup S) ∧ 0 ≤ sSup S ∧
      ∀ x ≥ 0, x ≠ sSup S → H (sSup S)<H x  := by sorry
