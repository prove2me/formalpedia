-- Prove2me | Theorems.hex_b5.hex_15.Thm_P2M_GlobalTheory_AdjLatO_incA_mul_tmul__9f15a59a82c5
-- name    : P2M_GlobalTheory_AdjLatO_incA_mul_tmul__9f15a59a82c5
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:04:23.521548+00:00
-- url     : https://prove2.me/theorems/b515e63e-07c6-5d03-a9dc-48172229f0bb
-- title:
--   P2 M Global Theory Adj Lat O inc A mul tmul  9f15a59a82c5: P2 M Global Theory Adj Lat O inc A mul tmul  9f15a59a82c5
-- statement:
--   The P2 M Global Theory Adj Lat O inc A mul tmul  9f15a59a82c5 construction uses the P2 M Global Theory Adj Lat O inc A mul tmul  9f15a59a82c5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianSkewAdjointMemAdjointHomLattice.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HermitianSkewAdjointMemAdjointHomLattice.lean#L18-L21

import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_6c.hex_62.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HermitianSkewAdjointMemAdjointHomLattice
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
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.AdjLatO
variable {D : D7}

theorem P2M_GlobalTheory_AdjLatO_incA_mul_tmul__9f15a59a82c5 (g e : D.host.E) (x : AF D.host.F) :
    incA D g * (x ⊗ₜ[D.host.F] e) = x ⊗ₜ[D.host.F] (g * e) := by sorry

alias «GlobalTheory».«AdjLatO».«incA_mul_tmul'» := P2M_GlobalTheory_AdjLatO_incA_mul_tmul__9f15a59a82c5
