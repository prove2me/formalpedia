-- Prove2me | Theorems.hex_d6.hex_70.Thm_GlobalTheory_TwAll_Model_norm_l
-- name    : GlobalTheory.TwAll.Model.norm_l
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:15:12.576052+00:00
-- url     : https://prove2.me/theorems/d6705c00-0bac-566e-a164-bbb418c0c277
-- title:
--   Model: norm l
-- statement:
--   The Model construction uses the norm l property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TypePreservedOfAdmissibleIntegral.lean#L62-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TypePreservedOfAdmissibleIntegral.lean#L62-L63

import Mathlib
import Definitions.hex_be.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleIndexBoundAllPowers
import Definitions.hex_25.hex_60.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ReadingAllLemmas
import Definitions.hex_18.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TypePreservedOfAdmissibleIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.IntegralHeckeForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.TwAll GlobalTheory.TwAll.Model
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
  {Y : NExp D.R D.host D.what₂ D.LL0 N X} {bkP : Formalism.MainNotions.BlochKatoReduction.Gen.BKPh X}
variable (T : NTh D.R D.host D.what₂ D.LL0 N X Y)

theorem GlobalTheory.TwAll.Model.norm_l (i : X.Tw) : ‖((X.l i : ℕ) : ℂ_[X.l i])‖ = ((X.l i : ℝ))⁻¹ := by sorry
