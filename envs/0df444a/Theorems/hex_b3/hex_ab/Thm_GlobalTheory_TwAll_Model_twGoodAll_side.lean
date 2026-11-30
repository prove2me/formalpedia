-- Prove2me | Theorems.hex_b3.hex_ab.Thm_GlobalTheory_TwAll_Model_twGoodAll_side
-- name    : GlobalTheory.TwAll.Model.twGoodAll_side
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:11:01.5295+00:00
-- url     : https://prove2.me/theorems/b3ab94fa-6e24-5863-97dd-a546fc2aef72
-- title:
--   Model: tw Good All side
-- statement:
--   The Model construction uses the tw Good All side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TypePreservedOfAdmissibleIntegral.lean#L45-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TypePreservedOfAdmissibleIntegral.lean#L45-L52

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

theorem GlobalTheory.TwAll.Model.twGoodAll_side {D : D7} {C : NChoice D} {I : TwIn D} (h : TwGoodAtAll D C I) (w)
    (hw : D.what₂.muAt w ≠ D.what₂.mu0) (b : Bool) (a : ℤ) (ha : IsCoprime a (D.ntw.l (C.twI w) : ℤ)) :
    TwGoodOne D I (C.twI w) b (C.Q w) (C.k' w) (C.psi' w ^ a) := by sorry
