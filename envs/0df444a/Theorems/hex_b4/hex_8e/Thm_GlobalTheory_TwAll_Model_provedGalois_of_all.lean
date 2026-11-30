-- Prove2me | Theorems.hex_b4.hex_8e.Thm_GlobalTheory_TwAll_Model_provedGalois_of_all
-- name    : GlobalTheory.TwAll.Model.provedGalois_of_all
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:10:57.716686+00:00
-- url     : https://prove2.me/theorems/b48e6a77-664c-5d94-affa-840c8c6da30d
-- title:
--   Model: proved Galois of all
-- statement:
--   The Model construction uses the proved Galois of all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TypePreservedOfAdmissibleIntegral.lean#L30-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TypePreservedOfAdmissibleIntegral.lean#L30-L33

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

theorem GlobalTheory.TwAll.Model.provedGalois_of_all {E : ExpDat Y} {N0 : X.Tw → ℕ} {i : X.Tw} (h : goodTwistExistsAllCoprimePowers Y bkP E N0 i) : TwistTheoremAtIndex Y bkP E N0 i := by sorry
