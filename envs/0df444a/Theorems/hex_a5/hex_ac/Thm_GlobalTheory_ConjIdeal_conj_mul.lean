-- Prove2me | Theorems.hex_a5.hex_ac.Thm_GlobalTheory_ConjIdeal_conj_mul
-- name    : GlobalTheory.ConjIdeal.conj_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T21:56:34.81446+00:00
-- url     : https://prove2.me/theorems/a5ac6c85-96ee-5fef-bef7-1312b7ff009d
-- title:
--   Conj Ideal: conj mul
-- statement:
--   The Conj Ideal construction uses the conj mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsConjugateInverseStaircaseModulusIdeal.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsConjugateInverseStaircaseModulusIdeal.lean#L28-L33

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_66.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemMulInvIff
import Definitions.hex_0e.hex_54.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsConjugateInverseStaircaseModulusIdeal
import Theorems.hex_ee.hex_c0.Thm_GlobalTheory_AdelicU_conj_mul
import Theorems.hex_66.hex_be.Thm_GlobalTheory_Mem_InfGroup_conj_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open GlobalTheory GlobalTheory.ConjIdeal
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.ConjIdeal.conj_mul (c : E →+* E) (hc : ∀ x, c (c x) = x) {A A' B B' : FractionalIdeal (𝓞 E)⁰ E}
    (hA : ∀ x, x ∈ A' ↔ c x ∈ A) (hB : ∀ x, x ∈ B' ↔ c x ∈ B) : ∀ x, x ∈ A' * B' ↔ c x ∈ A * B := by sorry
