-- Prove2me | Theorems.hex_8a.hex_af.Thm_GlobalTheory_Triple_Model_not_isTripleOf
-- name    : GlobalTheory.Triple.Model.not_isTripleOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:11:12.900146+00:00
-- url     : https://prove2.me/theorems/8aaf721d-6a82-5432-becd-8ad67d8f25d8
-- title:
--   Model: not is Triple Of
-- statement:
--   The Model construction uses the not is Triple Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsCharsOfReading.lean#L233-L237
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/IsCharsOfReading.lean#L233-L237

import Mathlib
import Definitions.hex_50.hex_81.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CharpolySmulOfProd
import Definitions.hex_bd.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharsOfReading
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Triple GlobalTheory.Triple.Model
open NumberField IsDedekindDomain Polynomial Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N
open Formalism.L2.Host (HChar CharFrame embLL0 eExp ValLL0)
open GlobalTheory.HeckeGal (Gab IsGlobalArtin)
open GlobalTheory.GalChar (IsGal toQ block)
open GlobalTheory.IndefiniteRowSideFullHecke.RayClassPrimeCounting (IsGaloisRepOf Zbar GalE toFb)
open scoped TensorProduct
variable {D : D7}

theorem GlobalTheory.Triple.Model.not_isTripleOf {X : NTw D.R D.host D.what₂ D.LL0 D.nd} (Y : NExp D.R D.host D.what₂ D.LL0 D.nd X) {i : X.Tw}
    (hi : X.NonzeroIndexPlace i) (s : X.Sig i) {P : PlE D.host} (hP : IsSplitPl D.host P) (hS : P ∉ X.S0 i)
    (h : X.hEig i s 0 P ≠ 1) : ¬ IsTripleOf Y := by sorry
