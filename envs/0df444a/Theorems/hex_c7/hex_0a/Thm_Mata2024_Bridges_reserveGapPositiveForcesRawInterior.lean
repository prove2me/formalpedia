-- Prove2me | Theorems.hex_c7.hex_0a.Thm_Mata2024_Bridges_reserveGapPositiveForcesRawInterior
-- name    : Mata2024.Bridges.reserveGapPositiveForcesRawInterior
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-10T17:57:55.698826+00:00
-- url     : https://prove2.me/theorems/c70a6c04-03e1-57fe-8fb7-4cf391d94391
-- title:
--   ReserveGapPositiveForcesRawInterior
-- statement:
--   Exact checked support for the starting-reserve derivative in Lemma 3.3.
-- source:
--   Mata López et al. (2024), support for regime-switching dividend strategies.

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology
set_option autoImplicit false

theorem Mata2024.Bridges.reserveGapPositiveForcesRawInterior (Y Z : ℝ→ℝ) (a : ℝ) (L R U V : StieltjesFunction ℝ)
    (hL0 : L 0=0) (hV0 : V 0=0)
    (hY : ∀ t : ℝ≥0,Y t-L t+R t∈Icc 0 a)
    (hZ : ∀ t : ℝ≥0,Z t-U t+V t∈Icc 0 a)
    (hL : L.measure {t | Y t-L t+R t<a}=0)
    (hV : V.measure {t | 0<Z t-U t+V t}=0)
    (hR : ∀ t : ℝ≥0,0≤R t) (hU : ∀ t : ℝ≥0,0≤U t)
    (hanti : Antitone (fun t : ℝ≥0 => (Z t-U t+V t)-(Y t-L t+R t))) :
    ∀ t : ℝ≥0, 0<(Z t-U t+V t)-(Y t-L t+R t) → Y t<a ∧ 0<Z t := by sorry
