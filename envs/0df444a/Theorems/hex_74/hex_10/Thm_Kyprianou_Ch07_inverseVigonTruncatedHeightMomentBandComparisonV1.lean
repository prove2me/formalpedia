-- Prove2me | Theorems.hex_74.hex_10.Thm_Kyprianou_Ch07_inverseVigonTruncatedHeightMomentBandComparisonV1
-- name    : Kyprianou.Ch07.inverseVigonTruncatedHeightMomentBandComparisonV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-04T06:43:46.247713+00:00
-- url     : https://prove2.me/theorems/74102761-97b1-5b54-942c-084fd69fa29e
-- title:
--   Two-sided integrated inverse-Vigon moment comparison from finite renewal bands
-- statement:
--   Let Π, ΠH and U be s-finite Borel measures on the real line satisfying the inverse-Vigon tail law for every u>0. Assume every half-open band U([0,r)) is finite. Let A be nondecreasing and strictly positive on the positive half-line, and assume c r/A(r)≤U([0,r))≤C r/A(r) for constants c,C≥0 and r>0. For x≥0 put J=∫_{(0,∞)} t min(x,t)/A(t) Π(dt) and H=∫ (min(x,h))₊ ΠH(dh), in extended nonnegative reals. Then (c/4)J≤H≤CJ. This comparison is conditional on the stated inverse-Vigon identity and band estimates.
-- source:
--   Deterministic consequence of the inverse-Vigon integrated tail and renewal-band bounds, as used in Doney (2007), §6.2 and §6.4.

import Theorems.hex_cc.hex_46.Thm_Kyprianou_Ch07_renewalBandIntegratedKernelComparisonV1
import Theorems.hex_db.hex_b4.Thm_Kyprianou_Ch07_integratedPositiveJumpTailViaInverseVigonKernelV1
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

open MeasureTheory Filter Set
open scoped ENNReal

set_option autoImplicit false

namespace Kyprianou.Ch07

theorem inverseVigonTruncatedHeightMomentBandComparisonV1
    (Pi PiH U : Measure ℝ) [SFinite Pi] [SFinite PiH] [SFinite U]
    (A : ℝ → ℝ) (c C x : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C) (hx : 0 ≤ x)
    (hFin : ∀ r : ℝ, U (Ico 0 r) < ⊤)
    (hAmono : Monotone A) (hApos : ∀ r : ℝ, 0 < r → 0 < A r)
    (hBand : ∀ r : ℝ, 0 < r →
      c * r / A r ≤ U.real (Ico 0 r) ∧ U.real (Ico 0 r) ≤ C * r / A r)
    (hV : ∀ u : ℝ, 0 < u →
      PiH (Ioi u) = ∫⁻ z : ℝ in Ici 0, Pi (Ioi (u + z)) ∂U) :
    let J := ∫⁻ t : ℝ in Ioi 0, ENNReal.ofReal (t * min x t / A t) ∂Pi
    let H := ∫⁻ h : ℝ, ENNReal.ofReal (min x h) ∂PiH
    ENNReal.ofReal (c / 4) * J ≤ H ∧ H ≤ ENNReal.ofReal C * J := by
  sorry

end Kyprianou.Ch07
