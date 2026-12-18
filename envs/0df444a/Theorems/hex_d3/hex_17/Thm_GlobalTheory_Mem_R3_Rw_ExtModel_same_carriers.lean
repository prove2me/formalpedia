-- Prove2me | Theorems.hex_d3.hex_17.Thm_GlobalTheory_Mem_R3_Rw_ExtModel_same_carriers
-- name    : GlobalTheory.Mem.R3.Rw.ExtModel.same_carriers
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T08:55:58.055027+00:00
-- url     : https://prove2.me/theorems/d3179245-7c06-58b0-8dbd-362db7a0f0c2
-- title:
--   Ext Model: same carriers
-- statement:
--   The Ext Model construction uses the same carriers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroIndexPlacesAdelicDataResizedEq.lean#L17-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroIndexPlacesAdelicDataResizedEq.lean#L17-L30

import Mathlib
import Definitions.hex_5f.hex_86.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefAEqOfHeq
import Definitions.hex_c1.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroIndexPlacesAdelicDataResizedEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Cx Formalism.IndefR.RecTie
open scoped TensorProduct InnerProductSpace
open GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.Rw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B B' : Base} {f : Fr B.toPre} {f' : Fr B'.toPre} {T : TwDat B} {T' : TwDat B'} {w : ColW B f T} {w' : ColW B' f' T'}
  {Z : w.Lt} {Z' : w'.Lt}
set_option maxHeartbeats 2000000

theorem GlobalTheory.Mem.R3.Rw.ExtModel.same_carriers (h : Enl B B') : HEq (w'.st Z').toD7.host (w.st Z).toD7.host ∧ HEq (w'.st Z').toD7.sp (w.st Z).toD7.sp ∧
    HEq (tauE (w'.st Z').toD7) (tauE (w.st Z).toD7) ∧ HEq (fun V => GA (w'.st Z').toD7 V) (fun V => GA (w.st Z).toD7 V) ∧
    HEq (PolF (w'.st Z').toD7) (PolF (w.st Z).toD7) ∧ HEq (@Formalism.IndefR.Datum.WO (w'.st Z').toD7) (@Formalism.IndefR.Datum.WO (w.st Z).toD7) ∧
    HEq (@Bridge.Gf (w'.st Z').toD7) (@Bridge.Gf (w.st Z).toD7) ∧ HEq (w'.st Z').toD7.hc (w.st Z).toD7.hc ∧
    Formalism.IndefR.Datum.InfFam (w'.st Z').toD7 = Formalism.IndefR.Datum.InfFam (w.st Z).toD7 ∧
    HEq (@lieAt (w'.st Z').toD7) (@lieAt (w.st Z).toD7) ∧
    HEq (Formalism.L2.Pj.hostOfRecord (w'.st Z').toD7) (Formalism.L2.Pj.hostOfRecord (w.st Z).toD7) ∧
    HEq (Formalism.L2.Pj.datumOfRecord (w'.st Z').toD7) (Formalism.L2.Pj.datumOfRecord (w.st Z).toD7) := by sorry
