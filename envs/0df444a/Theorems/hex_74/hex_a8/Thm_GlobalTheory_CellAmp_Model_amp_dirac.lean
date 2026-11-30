-- Prove2me | Theorems.hex_74.hex_a8.Thm_GlobalTheory_CellAmp_Model_amp_dirac
-- name    : GlobalTheory.CellAmp.Model.amp_dirac
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:17:50.137203+00:00
-- url     : https://prove2.me/theorems/74a8ec37-7125-5d42-8087-dd3963329029
-- title:
--   Model: amp dirac
-- statement:
--   The Model construction uses the amp dirac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CellDataExists.lean#L15-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CellDataExists.lean#L15-L22

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellAmp GlobalTheory.CellAmp.Model
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S

theorem GlobalTheory.CellAmp.Model.amp_dirac {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [CompleteSpace Wp]
    [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] (R : BranchingSupport.Rep k r) (l : R.H → Wp) (l' : R.H → Wq) (w : R.H)
    (x : Mt k r) (γ : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) (η : Wq) :
    amp R l l' w (Measure.dirac x) γ η =
      ⟪l' (R.σ (Matrix.of x) w), η⟫_ℂ • l (R.σ (γ * Matrix.of x) w) := by sorry
