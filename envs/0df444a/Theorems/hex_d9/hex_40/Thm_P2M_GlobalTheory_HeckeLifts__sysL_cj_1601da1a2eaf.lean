-- Prove2me | Theorems.hex_d9.hex_40.Thm_P2M_GlobalTheory_HeckeLifts__sysL_cj_1601da1a2eaf
-- name    : P2M_GlobalTheory_HeckeLifts__sysL_cj_1601da1a2eaf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:47:10.536116+00:00
-- url     : https://prove2.me/theorems/d9407d52-b767-5dad-a9dd-393baf38287a
-- title:
--   P2 M Global Theory Hecke Lifts  sys L cj 1601da1a2eaf: P2 M Global Theory Hecke Lifts  sys L cj 1601da1a2eaf
-- statement:
--   The P2 M Global Theory Hecke Lifts  sys L cj 1601da1a2eaf construction uses the P2 M Global Theory Hecke Lifts  sys L cj 1601da1a2eaf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeThetaLiftTwistedModelIffUntwisted.lean#L133-L143
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeThetaLiftTwistedModelIffUntwisted.lean#L133-L143

import Mathlib
import Definitions.hex_1a.hex_84.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodGeneric
import Definitions.hex_16.hex_12.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeOpsIffHeckeLiftsAt
import Definitions.hex_1e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HeckeThetaLiftTwistedModelIffUntwisted
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open Formalism.L2.Col
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.HeckeLifts₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open HeckeLiftsCompare
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat3 D A3 Ks} {F : Face3 D A3}

theorem P2M_GlobalTheory_HeckeLifts__sysL_cj_1601da1a2eaf (R : RealDat3 D A3 Ks) (j : Fin D.R.m) (p : A3.fam3.base3.Ix) (x : (A3.liftI j A3.A.fam.μ0).OpIx → ℂ) :
    SysL A3 j p (fun i => cj (twAt D.what₂.embLL A3.A.v0) (x i)) ↔ SysC A3 j p x := by sorry

alias «GlobalTheory».«HeckeLifts₂».«sysL_cj» := P2M_GlobalTheory_HeckeLifts__sysL_cj_1601da1a2eaf
