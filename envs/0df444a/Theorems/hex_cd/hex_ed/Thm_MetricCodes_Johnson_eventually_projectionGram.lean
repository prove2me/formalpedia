-- Prove2me | Theorems.hex_cd.hex_ed.Thm_MetricCodes_Johnson_eventually_projectionGram
-- name    : MetricCodes.Johnson.eventually_projectionGram
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:55:27.636998+00:00
-- url     : https://prove2.me/theorems/cded8cc5-56e3-4258-8c95-74566086c52e
-- title:
--   MetricCodes.Johnson.eventually_projectionGram
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | MetricCodes | external Lean 4.33.1 validation; bundle SHA256 71efd718b78c759bacc3930a694e994b71f3298c205f9195221b6370cac788b3

import Definitions.hex_6a.hex_34.Def_SpherePacking
import Definitions.hex_f4.hex_9b.Def_MetricCodes
set_option autoImplicit true
set_option backward.isDefEq.respectTransparency.types false
open MetricCodes
open MetricCodes.Johnson
noncomputable section
set_option autoImplicit false
open Filter Topology
open scoped Topology
open MetricCodes.Johnson.Asymptotics

theorem MetricCodes.Johnson.eventually_projectionGram
    {d a b g u : ℝ}
    (h : Feasible d a b g u) :
    ∀ᶠ n : ℕ in atTop,
      Nonempty
        (ProjectionGram n (shellWeight a n)
          (supportDegree b n) (complementDegree g n)
          (terminalDegree u n)) := by sorry
