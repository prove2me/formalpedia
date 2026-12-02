-- Prove2me | Theorems.hex_d0.hex_74.Thm_DeGiorgi_le_mul_rpow_of_inv_rpow_mul_le
-- name    : DeGiorgi.le_mul_rpow_of_inv_rpow_mul_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T18:11:25.566152+00:00
-- url     : https://prove2.me/theorems/d0748d88-2820-5c1b-9d44-41c69bb74501
-- title:
--   De Giorgi: le mul rpow of inv rpow mul le
-- statement:
--   The De Giorgi construction uses the le mul rpow of inv rpow mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L192-L204
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/Oscillation/Campanato.lean#L192-L204

import Definitions.hex_08.hex_57.Def_DeGiorgi_Oscillation_BMO
import Definitions.hex_93.hex_46.Def_DeGiorgi_Oscillation_Campanato
set_option autoImplicit false
noncomputable section
open MeasureTheory Metric Filter Set
open scoped ENNReal NNReal Topology
open DeGiorgi
variable {d : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin d)

theorem DeGiorgi.le_mul_rpow_of_inv_rpow_mul_le
    {a C r α : ℝ} (hr : 0 < r)
    (h : r⁻¹ ^ α * a ≤ C) :
    a ≤ C * r ^ α := by sorry
