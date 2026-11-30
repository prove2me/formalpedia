-- Prove2me | Theorems.hex_4e.hex_37.Thm_Kyprianou_Ch05_indexOneNormalisedTailLimitV1
-- name    : Kyprianou.Ch05.indexOneNormalisedTailLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:59:32.322068+00:00
-- url     : https://prove2.me/theorems/4e37c5c3-bea3-45e7-b206-b1224b2ed10a
-- title:
--   At regular variation index one all normalised positive Levy tails vanish
-- statement:
--   At regular variation index one all normalised positive Levy tails vanish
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

theorem Kyprianou.Ch05.indexOneNormalisedTailLimitV1 (d : Real) (Pi : Measure Real) (Phi : Real → Real)
    (h : IsKilledLaplaceTriplet 0 d Pi Phi) (l : Filter Real)
    (hp : ∀ᶠ x in l, 0 < x) (hPhi : ∀ t : Real, 0 < t → 0 < Phi t)
    (hRV : Tendsto (fun x : Real => Phi (2*(1/x))/Phi (1/x)) l (nhds 2))
    (e : Real) (he : 0 < e) :
    Tendsto (fun x : Real => (Pi (Ioi (e*x))).toReal/Phi (1/x)) l (nhds 0) := by sorry
