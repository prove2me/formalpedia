-- Prove2me | Theorems.hex_4f.hex_bc.Thm_HeckeCharacterValueBounds_GlobalTheory_CompanionTheory_CharValues_exp_lt_one
-- name    : HeckeCharacterValueBounds.GlobalTheory.CompanionTheory.CharValues.exp_lt_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:57:14.79434+00:00
-- url     : https://prove2.me/theorems/4fbcacf3-c6ff-5a56-bfd2-94b00cd9dc1b
-- title:
--   Char Values: exp lt one
-- statement:
--   The Char Values construction uses the exp lt one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeCharacterFiniteOrderValuesInField.lean#L29-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HeckeCharacterFiniteOrderValuesInField.lean#L29-L31

import Mathlib
import Definitions.hex_62.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RatInOfUnit
import Definitions.hex_ef.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocKIntMem
import Definitions.hex_55.hex_44.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExpNegOneLtOne
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_ca.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HeckeCharacterFiniteOrderValuesInField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterValueBounds
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped Pointwise TensorProduct InnerProductSpace ComplexOrder
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Grid GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle GlobalTheory.ConstRatio
open HeckeCharacterValueBounds.GlobalTheory HeckeCharacterValueBounds.GlobalTheory.CompanionTheory HeckeCharacterValueBounds.GlobalTheory.CompanionTheory.CharValues
open Formalism.L2.Host
variable {E : Type} [Field E] [NumberField E]

theorem HeckeCharacterValueBounds.GlobalTheory.CompanionTheory.CharValues.exp_lt_one (m : ℕ) : (WithZero.exp (-((m : ℤ) + 1)) : WithZero (Multiplicative ℤ)) < 1 := by sorry
