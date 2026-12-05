-- Prove2me | Theorems.hex_8f.hex_aa.Thm_Kyprianou_Ch06_realLevyProcess_div_const
-- name    : Kyprianou.Ch06.realLevyProcess_div_const
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T11:31:46.832012+00:00
-- url     : https://prove2.me/theorems/8faa2b2b-5595-5b0c-9c6d-426a7ec231c9
-- title:
--   Spatial division preserves the real Lévy process law
-- statement:
--   A real Lévy process remains a real Lévy process after division of all its values by a fixed real constant. This is the measurable-path version of spatial scaling, in the interface using joint independent increments and càdlàg paths.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped NNReal ENNReal

open Kyprianou.Ch06

/-- Division of a real Lévy path by a deterministic spatial scale
preserves every clause of the Chapter 6 Lévy predicate. -/

theorem Kyprianou.Ch06.realLevyProcess_div_const {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → ℝ) (hX : IsRealLevyProcess P X) (a : ℝ) :
    IsRealLevyProcess P (fun t ω => X t ω / a) := by sorry
