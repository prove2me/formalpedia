-- Prove2me | Theorems.hex_c2.hex_9e.Thm_DeGiorgi_norm_gradLpOfWitness_eq
-- name    : DeGiorgi.norm_gradLpOfWitness_eq
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T15:55:09.619213+00:00
-- url     : https://prove2.me/theorems/c29e68ba-88e1-5eca-96bf-f2a3ab578eb2
-- title:
--   De Giorgi: norm grad Lp Of Witness eq
-- statement:
--   The De Giorgi construction uses the norm grad Lp Of Witness eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L139-L149
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/WeakFormulation/SmoothTests.lean#L139-L149

import Definitions.hex_f4.hex_45.Def_DeGiorgi_WeakFormulation_SolutionInterfaces
import Definitions.hex_fd.hex_99.Def_DeGiorgi_WeakFormulation_SmoothTests
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.norm_gradLpOfWitness_eq
    {Ω : Set E} {u : E → ℝ} (hu : MemW1pWitness 2 u Ω) :
    ‖gradLpOfWitness hu‖ =
      (∫ x, ‖hu.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ)) := by sorry
