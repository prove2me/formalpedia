-- Prove2me | Theorems.hex_8b.hex_3b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ProjectiveLiftExistence_projLift_apply
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence.projLift_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T20:59:13.231157+00:00
-- url     : https://prove2.me/theorems/8b3b4dd7-2362-5155-832d-f5fe867daf63
-- title:
--   Projective Lift Existence: proj Lift apply
-- statement:
--   The Projective Lift Existence construction uses the proj Lift apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ProjectiveLiftExistence.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/ProjectiveLiftExistence.lean#L24-L25

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_b3.hex_ce.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ProjectiveLiftExistence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]

theorem GlobalTheory.IndefiniteRowSideFullHecke.ProjectiveLiftExistence.projLift_apply (R : RealDat D A Ks) (t : T) (x : (R.HX t).H) :
    projLift R t x = postOn (R.MY 0) R.e0 (PiTensorProduct.lift.symm (R.thDn t x)) := by sorry
