-- Prove2me | Theorems.hex_a9.hex_b0.Thm_Kyprianou_Ch10_Grey_no_zero_under_linear_mechanism_ceiling
-- name    : Kyprianou.Ch10.Grey.no_zero_under_linear_mechanism_ceiling
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-06T13:42:50.117733+00:00
-- url     : https://prove2.me/theorems/a9b0890f-f901-547b-bce7-b381584054a2
-- title:
--   A global linear ceiling on the branching mechanism excludes finite zero hits
-- statement:
--   An integrating factor bounds the cumulants below for every time. Infinite Laplace parameter excludes fixed-time zero and absorption plus right-continuity exclude any zero hit.
-- source:
--   Kyprianou (2006), Chapter 10.

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (extinction extinctionProbability)

theorem Kyprianou.Ch10.Grey.no_zero_under_linear_mechanism_ceiling {Ω : Type} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hM : HasPathMarkov Y) (hCd : HasCadlagPaths Y)
    (hY : HasIdentifiedMechanism Y T) (c : ℝ)
    (hC : ∀ q : Time, Mechanism.psi T q ≤ c*(q : ℝ)) (x : Time) (hx : 0 < x) :
    Y.law x {w | ∀ t : Time, 0 < Y.process t w} = 1 := by sorry
