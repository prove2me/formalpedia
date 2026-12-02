-- Prove2me | Theorems.hex_d4.hex_6d.Thm_DeGiorgi_smoothFunToLp_add
-- name    : DeGiorgi.smoothFunToLp_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:55:09.64317+00:00
-- url     : https://prove2.me/theorems/d46dd7fd-c092-54c6-ab35-004b51f02a90
-- title:
--   De Giorgi: smooth Fun To Lp add
-- statement:
--   The De Giorgi construction uses the smooth Fun To Lp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L167-L176
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L167-L176

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.smoothFunToLp_add
    {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v) :
    smoothFunToLp hΩ (hu.add hv) = smoothFunToLp hΩ hu + smoothFunToLp hΩ hv := by sorry
