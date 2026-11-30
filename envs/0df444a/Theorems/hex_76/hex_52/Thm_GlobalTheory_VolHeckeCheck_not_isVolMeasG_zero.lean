-- Prove2me | Theorems.hex_76.hex_52.Thm_GlobalTheory_VolHeckeCheck_not_isVolMeasG_zero
-- name    : GlobalTheory.VolHeckeCheck.not_isVolMeasG_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T08:10:09.959677+00:00
-- url     : https://prove2.me/theorems/7652fe57-1f43-5c15-9204-ad3c6a18f4df
-- title:
--   Vol Hecke Check: not is Vol Meas G zero
-- statement:
--   The Vol Hecke Check construction uses the not is Vol Meas G zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NotHasInfExpThird.lean#L26-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/NotHasInfExpThird.lean#L26-L30

import Mathlib
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.VolHeckeCheck
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem GlobalTheory.VolHeckeCheck.not_isVolMeasG_zero (D : D7) (W : HSp D) (P Q : D.what₂.Tau → ℕ) : ¬ IsVolMeasG D W P Q 0 := by sorry
