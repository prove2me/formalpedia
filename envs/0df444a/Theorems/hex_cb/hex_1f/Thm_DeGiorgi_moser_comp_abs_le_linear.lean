-- Prove2me | Theorems.hex_cb.hex_1f.Thm_DeGiorgi_moser_comp_abs_le_linear
-- name    : DeGiorgi.moser_comp_abs_le_linear
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-01T23:36:46.212983+00:00
-- url     : https://prove2.me/theorems/cb1f7ce3-e4ed-56a8-8b09-05a6f22c71e1
-- title:
--   De Giorgi: moser comp abs le linear
-- statement:
--   The De Giorgi construction uses the moser comp abs le linear property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L583-L598
-- source:
--   https://github.com/scottnarmstrong/DeGiorgi/blob/4c1b3077d3782b24065184df4ba59501b2e56fc7/DeGiorgi/MoserIteration/CutoffPrep/Basics.lean#L583-L598

import Definitions.hex_bd.hex_92.Def_DeGiorgi_MoserIteration_Sequences
import Mathlib.Topology.MetricSpace.Thickening
import Definitions.hex_0d.hex_f1.Def_DeGiorgi_MoserIteration_CutoffPrep_Basics
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d

theorem DeGiorgi.moser_comp_abs_le_linear
    {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ (⊤ : ℕ∞) Φ) (hΦ0 : Φ 0 = 0)
    (hΦ'_bdd : ∃ M, ∀ t, |deriv Φ t| ≤ M) :
    ∃ M, 0 ≤ M ∧ ∀ t, |Φ t| ≤ M * |t| := by sorry
