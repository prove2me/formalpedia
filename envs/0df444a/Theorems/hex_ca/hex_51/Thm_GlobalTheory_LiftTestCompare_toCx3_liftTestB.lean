-- Prove2me | Theorems.hex_ca.hex_51.Thm_GlobalTheory_LiftTestCompare_toCx3_liftTestB
-- name    : GlobalTheory.LiftTestCompare.toCx3_liftTestB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T03:35:00.597973+00:00
-- url     : https://prove2.me/theorems/ca51b1fb-62c0-55d1-8d39-3acec2132ccd
-- title:
--   Lift Test Compare: to Cx3 lift Test B
-- statement:
--   The Lift Test Compare construction uses the to Cx3 lift Test B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftsRationalIffRecord.lean#L74-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftsRationalIffRecord.lean#L74-L78

import Mathlib
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_55.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_CoordRat
import Definitions.hex_9d.hex_66.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatThOfLiftTest
import Definitions.hex_e4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicFormsBasisInjective
import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_10.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftsRationalIffRecord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Module NumberField
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.LiftTestCompare
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.Rat GlobalTheory.IndefiniteRowSideFullHecke.GoodLiftPhase GlobalTheory.TwistPlacesObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat3 D A3 Ks) (F : Face3 D A3)

theorem GlobalTheory.LiftTestCompare.toCx3_liftTestB (b : Bool) :
    LiftTestB (R.toCx3 F) b ↔ LiftTestB (cxPhase R.toRealDat F.lv2 fun j => cj (twAt D.what₂.embLL A3.A.v0) (R.phs j)) b := by sorry
