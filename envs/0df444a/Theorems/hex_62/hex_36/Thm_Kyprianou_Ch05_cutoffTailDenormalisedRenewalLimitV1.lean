-- Prove2me | Theorems.hex_62.hex_36.Thm_Kyprianou_Ch05_cutoffTailDenormalisedRenewalLimitV1
-- name    : Kyprianou.Ch05.cutoffTailDenormalisedRenewalLimitV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T23:50:07.064406+00:00
-- url     : https://prove2.me/theorems/62363252-b1a1-5589-936d-977204a3da96
-- title:
--   Denormalised cutoff Lévy-tail renewal convergence
-- statement:
--   Undo the positive normalisation in the bounded antitone cutoff renewal theorem by integral congruence on the two restricted measures.
-- source:
--   Kyprianou (2006), Theorem 5.7

import Mathlib
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false

theorem Kyprianou.Ch05.cutoffTailDenormalisedRenewalLimitV1
    (V Pi : Measure Real) (mu a b C : Real) (hmu : 0 < mu)
    (hfinite : ∀ x : Real, V (Icc 0 x) ≠ ⊤)
    (hBlackwell : ∀ r : Real, 0 < r →
      Tendsto (fun x : Real => (V (Ioc x (x+r))).toReal) atTop (nhds (r/mu)))
    (hC : 0 < C) (g : Real → Real) (hg : Antitone g)
    (hn : ∀ t, 0 ≤ g t) (hb : ∀ t, g t ≤ 1)
    (heq : ∀ t : Real, 0 ≤ t → C * g t = (Pi (Ioi (a+t))).toReal)
    (hi : Integrable (fun t : Real => if b < t then g t else 0)) :
    Tendsto (fun x : Real => ∫ v in Icc 0 x,
      (if b < x-v then (Pi (Ioi (a+(x-v)))).toReal else 0) ∂V) atTop
      (nhds ((∫ t in Ici 0, (if b < t then (Pi (Ioi (a+t))).toReal else 0) ∂volume) / mu)) := by sorry
