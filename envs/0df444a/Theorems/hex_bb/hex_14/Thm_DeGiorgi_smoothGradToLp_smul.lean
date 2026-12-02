-- Prove2me | Theorems.hex_bb.hex_14.Thm_DeGiorgi_smoothGradToLp_smul
-- name    : DeGiorgi.smoothGradToLp_smul
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:55:20.429339+00:00
-- url     : https://prove2.me/theorems/bb143de3-8aa8-5cf2-bfd6-7aa78523b0bf
-- title:
--   De Giorgi: smooth Grad To Lp smul
-- statement:
--   The De Giorgi construction uses the smooth Grad To Lp smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L255-L270
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L255-L270

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.smoothGradToLp_smul
    {Ω : Set E} (hΩ : IsOpen Ω) (c : ℝ) {u : E → ℝ}
    (hu : IsSmoothTestOn Ω u) :
    smoothGradToLp hΩ (hu.smul c) = c • smoothGradToLp hΩ hu := by sorry
