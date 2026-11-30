-- Prove2me | Theorems.hex_bc.hex_a8.Thm_FirstPassageLinearTransport_timeoutSeparatedFailureEnvelope_density_sharp_le
-- name    : FirstPassageLinearTransport.timeoutSeparatedFailureEnvelope_density_sharp_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:46:31.984958+00:00
-- url     : https://prove2.me/theorems/bca86c84-edc7-49f0-97a7-ac06bd5b9931
-- title:
--   First Passage Linear Transport: timeout Separated Failure Envelope density sharp le
-- statement:
--   Full separated timeout-envelope estimate retaining the exact low rate.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutEndpointProfile.lean#L27-L150
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutEndpointProfile.lean#L27-L150

import Definitions.hex_f0.hex_70.Def_FirstPassageLinearTransport_TimeoutExecution
import Definitions.hex_fb.hex_df.Def_FirstPassageLinearTransport_MovingEndpointParameters
import Definitions.hex_c1.hex_e4.Def_FirstPassageLinearTransport_MovingEndpointAsymptotics
import Definitions.hex_7d.hex_6f.Def_FirstPassageLinearTransport_OrbitCeiling
import Definitions.hex_90.hex_69.Def_FirstPassageLinearTransport_TimeoutEndpointProfile
set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped BigOperators Real Topology
noncomputable section

theorem FirstPassageLinearTransport.timeoutSeparatedFailureEnvelope_density_sharp_le
    {P : TimeoutHighRunData} {K₀ : ℝ} {rStar : ℚ}
    {M L S : ℕ} {H dHi C b₀ b : ℝ}
    (hrStar : 0 < rStar) (hStarHi : rStar ≤ P.rHi)
    (hStarLo : (rStar : ℝ) ≤ movingLowRatio K₀ L)
    (hM : 1 ≤ M) (hLS : L + 1 ≤ S) (hSM : S < M) (hL : 2 ≤ L)
    (hH0 : 0 ≤ H) (hC : 0 ≤ C)
    (hnextPos : ∀ p ∈ Finset.Icc (L + 1) S,
      0 < timeoutTargetRank K₀ L (p - 1))
    (hnextLt : ∀ p ∈ Finset.Icc (L + 1) S,
      timeoutTargetRank K₀ L (p - 1) < p)
    (hsmall : ∀ q ∈ Finset.Icc L (M - 1),
      ((((q + 2 : ℕ) : ℚ) / rStar) /
        ((2 ^ q : ℕ) : ℚ)) ≤ 1 / 3)
    (hTimes : ∀ q ∈ Finset.Icc L (M - 1),
      ((timeoutFeasibleTimes P K₀ L M S q).card : ℝ) ≤ H)
    (hInitial :
      ((shellInitialWindowBad M (timeoutHighTolerance P M M)).card : ℝ) /
        (2 : ℝ) ^ M ≤ dHi)
    (hHigh : ∀ q ∈ Finset.Icc (S + 1) (M - 1),
      ((landingBad q (timeoutHighTolerance P M (q - 1))).card : ℝ) /
        (2 : ℝ) ^ q ≤ dHi)
    (hLow : ∀ p ∈ Finset.Icc (L + 1) S,
      ((timeoutLandingBad K₀ L p).card : ℝ) / (2 : ℝ) ^ p ≤
        (C / Real.sqrt ((p - 1 : ℕ) : ℝ)) *
          Real.exp (-(b * ((p - 1 : ℕ) : ℝ))))
    (hb₀ : 0 < b₀) (hb₀b : b₀ ≤ b) :
    ((timeoutSeparatedFailureEnvelope P K₀ M L S).card : ℝ) /
        (2 : ℝ) ^ M ≤
      dHi + H * (1 + 6 / (rStar : ℝ)) * ((M : ℝ) + 1) ^ 2 * dHi +
        H * (1 + 6 / (rStar : ℝ)) *
          exactSharpCriticalLowSeriesConstant b₀ C *
            (Real.sqrt (L + 1) * Real.exp (-(b * (L : ℝ)))) := by sorry
