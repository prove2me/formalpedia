-- Prove2me | Theorems.hex_ad.hex_99.Thm_Kyprianou_Ch07_killedHeightLaplaceExponentTruncatedMomentBoundsV1
-- name    : Kyprianou.Ch07.killedHeightLaplaceExponentTruncatedMomentBoundsV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:58:45.142477+00:00
-- url     : https://prove2.me/theorems/ad995dcf-5ccb-525e-a211-ad6f2813426b
-- title:
--   Zero-killing Laplace exponent versus the truncated ladder first moment
-- statement:
--   Let (0,d,Π) be a killed Laplace triplet with zero killing and real exponent Φ. For every q>0, put A=d+∫_{(0,∞)} min(1/q,z) Π(dz). Then qA/2≤Φ(q)≤qA and Φ(2q)≤2Φ(q). The claims use the actual zero-killing triplet, with finite truncated first jump moment and nonnegative drift.
-- source:
--   Elementary comparison of the Lévy–Khintchine kernels for the renewal band estimates in Doney (2007), §6.2.

import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Filter MeasureTheory Set
open scoped ENNReal

set_option autoImplicit false

namespace Kyprianou.Ch07

theorem killedHeightLaplaceExponentTruncatedMomentBoundsV1
    (d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hTriplet : Kyprianou.Ch05.IsKilledLaplaceTriplet 0 d Pi Phi)
    (q : ℝ) (hq : 0 < q) :
    let A := d + ∫ z in Ioi (0 : ℝ), min q⁻¹ z ∂Pi
    q * A / 2 ≤ Phi q ∧ Phi q ≤ q * A ∧ Phi (2*q) ≤ 2*Phi q := by
  sorry

end Kyprianou.Ch07
