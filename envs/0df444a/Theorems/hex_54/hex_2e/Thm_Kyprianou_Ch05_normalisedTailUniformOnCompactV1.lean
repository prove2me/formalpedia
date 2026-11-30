-- Prove2me | Theorems.hex_54.hex_2e.Thm_Kyprianou_Ch05_normalisedTailUniformOnCompactV1
-- name    : Kyprianou.Ch05.normalisedTailUniformOnCompactV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-27T17:38:45.842958+00:00
-- url     : https://prove2.me/theorems/542e7605-43c9-443e-9ac8-cbc19850a292
-- title:
--   Regularly varying Levy tails converge uniformly on positive compact intervals
-- statement:
--   Regularly varying Levy tails converge uniformly on positive compact intervals
-- source:
--   Kyprianou (2006), Theorem 5.16

import Mathlib
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch05.normalisedTailUniformOnCompactV1 (Pi : Measure Real) (k : Real → Real) (l : Filter Real) (alpha a b : Real)
    (ha : 0 < alpha) (hb : alpha < 1) (hA : 0 < a) (hab : a ≤ b)
    (hp : ∀ᶠ x in l, 0 < x ∧ 0 < k x)
    (hPi : (∫⁻ z in Ioi (0 : Real), ENNReal.ofReal (min 1 z) ∂Pi) < ⊤)
    (hlim : ∀ r : Real, 0 < r → Tendsto
      (fun x => (Pi (Ioi (r*x))).toReal/k x) l
      (nhds (r^(-alpha)/Real.Gamma (1-alpha)))) :
    ∀ e : Real, 0 < e → ∀ᶠ x in l, ∀ r ∈ Icc a b,
      |(Pi (Ioi (r*x))).toReal/k x-r^(-alpha)/Real.Gamma (1-alpha)| < e := by sorry
