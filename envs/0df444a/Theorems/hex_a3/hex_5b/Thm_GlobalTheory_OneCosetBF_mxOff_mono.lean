-- Prove2me | Theorems.hex_a3.hex_5b.Thm_GlobalTheory_OneCosetBF_mxOff_mono
-- name    : GlobalTheory.OneCosetBF.mxOff_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-07T22:04:44.929903+00:00
-- url     : https://prove2.me/theorems/a35bceda-cfcb-569d-a166-6eda6302f70b
-- title:
--   One Coset BF: mx Off mono
-- statement:
--   The One Coset BF construction uses the mx Off mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemCongGrpIff.lean#L115-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemCongGrpIff.lean#L115-L116

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_d7.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicPointComponentsAtPlacesLatticesVacua
import Definitions.hex_a4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemCongGrpIff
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
open GlobalTheory GlobalTheory.OneCosetBF
variable {D : D7}
variable {W : HSp D} {ρ : ℕ}

theorem GlobalTheory.OneCosetBF.mxOff_mono {P Q : GlobalTheory.FinPl.Pl D → Prop} (h : ∀ w, Q w → P w) {m n : ℕ} {y : Mx D m n} (hy : MxOff P y) :
    MxOff Q y := by sorry
