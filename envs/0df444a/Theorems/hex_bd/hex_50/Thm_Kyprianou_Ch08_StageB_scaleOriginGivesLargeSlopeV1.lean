-- Prove2me | Theorems.hex_bd.hex_50.Thm_Kyprianou_Ch08_StageB_scaleOriginGivesLargeSlopeV1
-- name    : Kyprianou.Ch08.StageB.scaleOriginGivesLargeSlopeV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-05T13:44:34.119436+00:00
-- url     : https://prove2.me/theorems/bd50535a-44f8-58c3-9b3c-9f655e7cd4df
-- title:
--   The scale origin determines a strict eventual positive Laplace slope
-- statement:
--   If W(0) is smaller than the reciprocal of a positive bound, the Laplace exponent exceeds that bound times the argument eventually.
-- source:
--   Kyprianou (2006), Chapter 8, supporting lemma.

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_eb.hex_4c.Thm_Kyprianou_Ch08_StageB_laplaceScaleAbelianOriginV1
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

open MeasureTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem Kyprianou.Ch08.StageB.scaleOriginGivesLargeSlopeV1 (ψ W : ℝ → ℝ) (hW : IsQScale ψ 0 W)
    (hDomain : IsScaleTransformDomainBridge ψ 0)
    (b : ℝ) (hb : 0 < b) (hWb : W 0 < b⁻¹) :
    ∀ᶠ θ : ℝ in atTop, b < ψ θ/θ := by sorry
