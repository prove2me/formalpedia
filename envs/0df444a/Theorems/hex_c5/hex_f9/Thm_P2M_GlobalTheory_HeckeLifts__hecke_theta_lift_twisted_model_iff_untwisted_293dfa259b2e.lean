-- Prove2me | Theorems.hex_c5.hex_f9.Thm_P2M_GlobalTheory_HeckeLifts__hecke_theta_lift_twisted_model_iff_untwisted_293dfa259b2e
-- name    : P2M_GlobalTheory_HeckeLifts__hecke_theta_lift_twisted_model_iff_untwisted_293dfa259b2e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:37.217485+00:00
-- url     : https://prove2.me/theorems/c5f9feae-6467-527e-ab04-a12534a9a0ac
-- title:
--   P2 M Global Theory Hecke Lifts  hecke theta lift twisted model iff untwisted 293dfa259b2e: P2 M Global Theory Hecke Lifts  hecke theta lift twisted model iff untwisted 293dfa259b2e
-- statement:
--   The P2 M Global Theory Hecke Lifts  hecke theta lift twisted model iff untwisted 293dfa259b2e construction uses the P2 M Global Theory Hecke Lifts  hecke theta lift twisted model iff untwisted 293dfa259b2e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeThetaLiftTwistedModelIffUntwisted.lean#L180-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/HeckeThetaLiftTwistedModelIffUntwisted.lean#L180-L198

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

theorem P2M_GlobalTheory_HeckeLifts__hecke_theta_lift_twisted_model_iff_untwisted_293dfa259b2e (hM : R.toRealDat.IsModels) (hph : ∀ j, R.phs j ≠ 0)
    (g : ∀ j t, (A3.liftI j t).OpIx → Module.End ℂ (R.HW j (sg0 D A3.A)).H) :
    HeckeIntertwiningLifts A3 (R.toCx3 F) (fun j t i => twE R F j (g j t i)) ↔ UntwL (R := R) g := by sorry

alias «GlobalTheory».«HeckeLifts₂».«hecke_theta_lift_twisted_model_iff_untwisted» := P2M_GlobalTheory_HeckeLifts__hecke_theta_lift_twisted_model_iff_untwisted_293dfa259b2e
