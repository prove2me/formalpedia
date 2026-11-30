-- Prove2me | Theorems.hex_4e.hex_08.Thm_MetricCodes_Johnson_SpectralAsymptotics_eventually_spectralGap_lt
-- name    : MetricCodes.Johnson.SpectralAsymptotics.eventually_spectralGap_lt
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:27.636998+00:00
-- url     : https://prove2.me/theorems/4e08308a-202d-42af-a58b-45555b0b7862
-- title:
--   MetricCodes.Johnson.SpectralAsymptotics.eventually_spectralGap_lt
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.Johnson
open MetricCodes.Johnson.SpectralAsymptotics
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped BigOperators Topology
open MetricCodes.Johnson.Asymptotics

theorem MetricCodes.Johnson.SpectralAsymptotics.eventually_spectralGap_lt
    {d a b g u : ℝ}
    (h : MetricCodes.Johnson.Feasible d a b g u) :
    ∀ᶠ n : ℕ in atTop,
      spectralGap d a b g u <
        MetricCodes.Johnson.topEigenvalue n (shellWeight a n)
          (supportDegree b n) (complementDegree g n)
          (terminalDegree u n) -
        MetricCodes.Johnson.threshold n (shellWeight a n)
          (Nat.ceil (d * (n : ℝ))) := by sorry
