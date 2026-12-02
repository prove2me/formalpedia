-- Prove2me | Theorems.hex_84.hex_54.Thm_DeGiorgi_smoothFunToLp_sub
-- name    : DeGiorgi.smoothFunToLp_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:55:46.36336+00:00
-- url     : https://prove2.me/theorems/8454ad99-0810-50e6-a452-ebdaae3aea35
-- title:
--   De Giorgi: smooth Fun To Lp sub
-- statement:
--   The De Giorgi construction uses the smooth Fun To Lp sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L188-L197
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L188-L197

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub

set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.smoothFunToLp_sub
    {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v) :
    smoothFunToLp hΩ (hu.sub hv) = smoothFunToLp hΩ hu - smoothFunToLp hΩ hv := by sorry
