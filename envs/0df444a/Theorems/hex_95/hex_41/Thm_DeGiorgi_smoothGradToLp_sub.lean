-- Prove2me | Theorems.hex_95.hex_41.Thm_DeGiorgi_smoothGradToLp_sub
-- name    : DeGiorgi.smoothGradToLp_sub
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:58:04.481684+00:00
-- url     : https://prove2.me/theorems/9541a10e-74dd-4475-adff-969dfe8e2351
-- title:
--   De Giorgi: smooth Grad To Lp sub
-- statement:
--   The De Giorgi construction uses the smooth Grad To Lp sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L272-L282
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L272-L282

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

theorem DeGiorgi.smoothGradToLp_sub
    {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v) :
    smoothGradToLp hΩ (hu.sub hv) = smoothGradToLp hΩ hu - smoothGradToLp hΩ hv := by sorry
