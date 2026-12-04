-- Prove2me | Theorems.hex_ba.hex_d4.Thm_Formalism_IndefR_Eqv_Act_jV_act
-- name    : Formalism.IndefR.Eqv.Act.jV_act
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:10:12.771023+00:00
-- url     : https://prove2.me/theorems/bad407c9-f080-56cd-bc5c-f9522c325b14
-- title:
--   Act: j V act
-- statement:
--   The Act construction uses the j V act property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GEqThF.lean#L55-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/GEqThF.lean#L55-L61

import Definitions.hex_ed.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqTie
import Definitions.hex_b6.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqUnit
import Definitions.hex_2a.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_GEqThF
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
open Formalism Formalism.IndefR Formalism.IndefR.Eqv Formalism.IndefR.Eqv.Act
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Links.RealDat Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
variable {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks)

theorem Formalism.IndefR.Eqv.Act.jV_act (hM : R.IsModels) (i : Fin D.R.m) (t : T) (g : G) (x : A.fam.amb.FL i t)
    (q0 : (levEnv (Vc D i) (R.βV i) (R.datVt i t)).Q) (hred0 : (R.B.L i t).act_tie.red q0 = g) :
    (R.HV i t).e (R.jV i t (A.fam.amb.opL i t (Sum.inr g) x)) =
      Bridge.g0Act (levEnv (Vc D i) (R.βV i) (R.datVt i t)).ch q0 ((R.HV i t).e (R.jV i t x)) := by sorry
