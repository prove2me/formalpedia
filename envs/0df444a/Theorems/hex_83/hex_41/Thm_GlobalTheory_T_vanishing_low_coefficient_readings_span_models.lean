-- Prove2me | Theorems.hex_83.hex_41.Thm_GlobalTheory_T_vanishing_low_coefficient_readings_span_models
-- name    : GlobalTheory.T.vanishing_low_coefficient_readings_span_models
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:26:40.467283+00:00
-- url     : https://prove2.me/theorems/8341db0c-4d95-5aab-9dd1-c1194061f63d
-- title:
--   T: vanishing low coefficient readings span models
-- statement:
--   The T construction uses the vanishing low coefficient readings span models property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/VanishingLowCoefficientReadingsSpanModelsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/VanishingLowCoefficientReadingsSpanModelsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_90.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_VanishingLowCoefficientReadingsSpanModels
import Definitions.hex_25.hex_64.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_CarchAt
import Definitions.hex_8d.hex_da.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_Generic
import Definitions.hex_7f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_VanishingLowCoefficientReadingsSpanModelsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.Pj.QAt Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions GlobalTheory.ArcCM GlobalTheory.Shares
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.vanishing_low_coefficient_readings_span_models : ∀ (D : D7) (T : Top D) (h : LawsP T) (j : ℕ), InR D j → ∀ (ka : WeightFamilies.Wt D j) (CR Tt cc : ℝ), (j < D.R.m → DetectQ h.toLawsCore j ka CR Tt cc) → RdOnto h j ka → MggOnto h j CR Tt cc ka := by sorry
