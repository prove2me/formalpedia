-- Prove2me | Theorems.hex_53.hex_7b.Thm_GlobalTheory_IdLatDual_hp_smul_left
-- name    : GlobalTheory.IdLatDual.hp_smul_left
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:58:00.431335+00:00
-- url     : https://prove2.me/theorems/537beb5a-ff4b-5aa5-8e6e-8256a01cab22
-- title:
--   Id Lat Dual: hp smul left
-- statement:
--   The Id Lat Dual construction uses the hp smul left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualFractionalIdealSmulLatticeOfNormOne.lean#L46-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/IsSelfDualFractionalIdealSmulLatticeOfNormOne.lean#L46-L48

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_32.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsSelfDualFractionalIdealSmulLatticeOfNormOne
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
noncomputable section
open GlobalTheory GlobalTheory.IdLatDual
variable {D : D7}
variable (S : HSp D)

theorem GlobalTheory.IdLatDual.hp_smul_left (s : D.host.E) (x y) : hp S (s • x) y = star s * hp S x y := by sorry
