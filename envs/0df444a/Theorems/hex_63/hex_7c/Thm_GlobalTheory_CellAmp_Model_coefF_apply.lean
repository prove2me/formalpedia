-- Prove2me | Theorems.hex_63.hex_7c.Thm_GlobalTheory_CellAmp_Model_coefF_apply
-- name    : GlobalTheory.CellAmp.Model.coefF_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:17:53.571258+00:00
-- url     : https://prove2.me/theorems/637ca77d-58f0-57bd-bada-75d5dfdab2d1
-- title:
--   Model: coef F apply
-- statement:
--   The Model construction uses the coef F apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CellDataExists.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CellDataExists.lean#L24-L27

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

theorem GlobalTheory.CellAmp.Model.coefF_apply {k r : ℕ} (L : LocBessel k r) (v v' : L.Hs) (ξ : L.Wp) (ξ' η : L.Wq)
    (g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) :
    coefF L v v' ξ ξ' g η = (⟪ξ', η⟫_ℂ * ⟪v, L.σ g v'⟫_ℂ) • ξ := by sorry
