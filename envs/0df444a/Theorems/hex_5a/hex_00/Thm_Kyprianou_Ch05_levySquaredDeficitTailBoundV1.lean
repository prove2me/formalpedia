-- Prove2me | Theorems.hex_5a.hex_00.Thm_Kyprianou_Ch05_levySquaredDeficitTailBoundV1
-- name    : Kyprianou.Ch05.levySquaredDeficitTailBoundV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:59:29.640327+00:00
-- url     : https://prove2.me/theorems/5a00302b-501c-42e4-b41c-07387ae9b426
-- title:
--   Squared Laplace deficit bounds the positive Levy tail
-- statement:
--   Squared Laplace deficit bounds the positive Levy tail
-- source:
--   Kyprianou (2006), Exercise 5.7

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05

theorem Kyprianou.Ch05.levySquaredDeficitTailBoundV1 (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (s e : Real) (hs : 0 < s) (he : 0 < e) :
    (Pi (Ioi (e/s))).toReal * (1-Real.exp (-e))^2 ≤ 2*Phi s-Phi (2*s) := by sorry
