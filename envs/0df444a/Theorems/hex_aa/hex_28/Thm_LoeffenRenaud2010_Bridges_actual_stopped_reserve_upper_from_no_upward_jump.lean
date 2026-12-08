-- Prove2me | Theorems.hex_aa.hex_28.Thm_LoeffenRenaud2010_Bridges_actual_stopped_reserve_upper_from_no_upward_jump
-- name    : LoeffenRenaud2010.Bridges.actual_stopped_reserve_upper_from_no_upward_jump
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-08T15:19:11.59351+00:00
-- url     : https://prove2.me/theorems/aa289d34-aa32-5d52-baa1-c635ba3e0b0c
-- title:
--   The terminal reserve stays below the preterminal upper cap
-- statement:
--   Use the left limit and exclude upward jumps at each strictly positive endpoint.
-- source:
--   Loeffen and Renaud (2010), support proof.

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Tactic.Linarith

open MeasureTheory Set Filter AvramDividend.Classical
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem LoeffenRenaud2010.Bridges.actual_stopped_reserve_upper_from_no_upward_jump {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (x B : ℝ) (hx : x ≤ B) (w : Ω) (s : ℝ≥0)
    (hPre : ∀ t < s, x+X.X t w ≤ B) :
    (if s = 0 then x-rightLimit D 0 w else riskProcess X x D s w) ≤ B := by
  sorry
