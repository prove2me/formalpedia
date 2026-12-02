-- Prove2me | Theorems.hex_4a.hex_fa.Thm_DeGiorgi_smoothGradToLp_add
-- name    : DeGiorgi.smoothGradToLp_add
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:55:09.612164+00:00
-- url     : https://prove2.me/theorems/4afa9f7e-990d-5407-ad86-370a4a4845d3
-- title:
--   De Giorgi: smooth Grad To Lp add
-- statement:
--   The De Giorgi construction uses the smooth Grad To Lp add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L236-L253
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L236-L253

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

theorem DeGiorgi.smoothGradToLp_add
    {Ω : Set E} (hΩ : IsOpen Ω) {u v : E → ℝ}
    (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v) :
    smoothGradToLp hΩ (hu.add hv) = smoothGradToLp hΩ hu + smoothGradToLp hΩ hv := by sorry
