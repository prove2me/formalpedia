-- Prove2me | Theorems.hex_63.hex_87.Thm_Formalism_IndefR_Links_models_args
-- name    : Formalism.IndefR.Links.models_args
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:52:08.379453+00:00
-- url     : https://prove2.me/theorems/6387399e-c6fe-56a5-a3a6-f6b648fc2e85
-- title:
--   Links: models args
-- statement:
--   The Links construction uses the models args property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExistW.lean#L156-L259
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LinksExistW.lean#L156-L259

import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist
import Definitions.hex_68.hex_bb.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksW
import Definitions.hex_b5.hex_76.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExistW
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
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.PeterssonHilbertSpace Formalism.IndefR.Eqv
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
set_option maxHeartbeats 1000000

theorem Formalism.IndefR.Links.models_args (hFD : MeasFDExists D) (hLD : MeasLevDefExists D) (hFund : FundDomExists D) (hSp : SpOK D)
    (hLev : LevOK D) (hHC : HCAll D) (hSch : SchurAll D) (hPet : PetAll D) (hSm : SmAll D) (hDim : DimOK D)
    (hAct : ActRep D) (hX : IdemClass A) (Q : RealDat D A Ks → Prop)
    (hQ1 : ∀ R HX HV HE HW gE gW jX jV νY fdY ν0 fd0 νX fdX νV fdV νW fdW BV, Q R →
      Q (R.upd1 HX HV HE HW gE gW jX jV νY fdY ν0 fd0 νX fdX νV fdV νW fdW BV))
    (R : RealDat D A Ks) (F : Face D A) (h : R.Pre0 F) (hq : Q R)
    (hLift : LiftsExist (Yc D 0) (R.βY 0) (R.dat0 R.triv) ∧ ∀ i, LiftsExist (Wc D i) (R.βW i) (R.datWp i R.triv)) :
    ∃ R' : RealDat D A Ks, R'.Pre1 F ∧ Q R' := by sorry
