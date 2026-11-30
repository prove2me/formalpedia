-- Prove2me | Theorems.hex_b4.hex_3d.Thm_FirstPassageLinearTransport_timeoutStrengthenedEndpointNaturalDensityDescentOfPackage
-- name    : FirstPassageLinearTransport.timeoutStrengthenedEndpointNaturalDensityDescentOfPackage
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-26T12:33:35.240888+00:00
-- url     : https://prove2.me/theorems/b43daf0d-deb2-4756-9104-bf1d1e449c35
-- title:
--   First Passage Linear Transport: timeout Strengthened Endpoint Natural Density Descent Of Package
-- statement:
--   Version 4 moving-endpoint assembly with one common shortcut/raw landing
--   and a prescribed divergent relative-height allowance on both trajectories.
--   The sharp critical buffer contains no secondary logarithmic debit.
--
--   Source: https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutEndpointNaturalDensity.lean#L178-L498
-- source:
--   https://github.com/shaikidris/FirstPassageLinearTransport-Palomar/blob/39a6ba1940a1523e7491e32889f61afd235bb8df/FirstPassageLinearTransport/TimeoutEndpointNaturalDensity.lean#L178-L498

import Definitions.hex_95.hex_c8.Def_FirstPassageLinearTransport_MovingEndpointAssembly
import Definitions.hex_10.hex_90.Def_FirstPassageLinearTransport_TimeoutEndpointAsymptotics
import Definitions.hex_ae.hex_b3.Def_FirstPassageLinearTransport_TimeoutEndpointWitness
import Definitions.hex_56.hex_25.Def_FirstPassageLinearTransport_TimeoutEndpointNaturalDensity
set_option autoImplicit true
open FirstPassageLinearTransport
open Filter
open scoped Real Topology
noncomputable section

theorem FirstPassageLinearTransport.timeoutStrengthenedEndpointNaturalDensityDescentOfPackage
    {A R : ℕ → ℝ} {Amax c beta : ℝ}
    (P : MovingEndpointParameterPackage Amax c beta)
    (hbuffer : Tendsto (sharpMovingRankBuffer A) atTop atTop)
    (hUpper : ∀ᶠ M : ℕ in atTop, A M ≤ Amax)
    (hR : Tendsto R atTop atTop) :
    ∃ S : Set ℕ, ∃ C : ℝ,
      0 < C ∧ NaturalDensityOne S ∧
      (∀ᶠ M : ℕ in atTop,
        shellExceptionalRatio S M ≤
          C * ((2 : ℝ) ^ (-(sharpMovingRankBuffer A M)) +
            (((M : ℝ) + 2) ^ (-P.epsilon))) + 4 / R M) ∧
      (∀ᶠ n : ℕ in atTop, n ∈ S →
        ∃ k ell : ℕ,
          (k : ℝ) < c * Real.log n ∧
          |driftGap * (k : ℝ) - (Nat.log 2 n : ℝ)| ≤
            C * Real.sqrt (((Nat.log 2 n : ℝ) + 2) *
              Real.log ((Nat.log 2 n : ℝ) + 2)) ∧
          |(2 * driftGap / 3) * (ell : ℝ) - (Nat.log 2 n : ℝ)| ≤
            C * Real.sqrt (((Nat.log 2 n : ℝ) + 2) *
              Real.log ((Nat.log 2 n : ℝ) + 2)) ∧
          (∀ j : ℕ, j ≤ k →
            |shortcutLogDeviation n j| ≤
              C * Real.sqrt (((Nat.log 2 n : ℝ) + 2) *
                Real.log ((Nat.log 2 n : ℝ) + 2))) ∧
          (∀ j : ℕ, j ≤ k →
            |(oddCount n j : ℝ) - (j : ℝ) / 2| ≤
              C * Real.sqrt (((Nat.log 2 n : ℝ) + 2) *
                Real.log ((Nat.log 2 n : ℝ) + 2))) ∧
          (∀ i : ℕ, i ≤ ell →
            |rawLogDeviation n i| ≤
              C * Real.sqrt (((Nat.log 2 n : ℝ) + 2) *
                Real.log ((Nat.log 2 n : ℝ) + 2))) ∧
          ell = rawTime n k ∧
          rawOrbit ell n = orbit k n ∧
          (orbit k n : ℝ) <
            C * (Real.log n) ^ (A (Nat.log 2 n)) ∧
          (∀ j : ℕ, j ≤ k →
            (orbit j n : ℝ) ≤
              (n : ℝ) * R (Nat.log 2 n) / 2) ∧
          (∀ i : ℕ, i ≤ ell →
            (rawOrbit i n : ℝ) ≤
              (n : ℝ) * R (Nat.log 2 n))) := by sorry
