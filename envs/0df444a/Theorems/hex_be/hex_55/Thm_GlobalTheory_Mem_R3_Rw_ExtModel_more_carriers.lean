-- Prove2me | Theorems.hex_be.hex_55.Thm_GlobalTheory_Mem_R3_Rw_ExtModel_more_carriers
-- name    : GlobalTheory.Mem.R3.Rw.ExtModel.more_carriers
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T08:55:54.531598+00:00
-- url     : https://prove2.me/theorems/be55cf08-fca4-544f-a475-bc8f423c7e36
-- title:
--   Ext Model: more carriers
-- statement:
--   The Ext Model construction uses the more carriers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroIndexPlacesAdelicDataResizedEq.lean#L151-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroIndexPlacesAdelicDataResizedEq.lean#L151-L163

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
variable {hX : B.fields.Ok} {Wt W₁ : Set B.places.Pl}
set_option maxHeartbeats 4000000

theorem GlobalTheory.Mem.R3.Rw.ExtModel.more_carriers (h : Enl B B') (i : Fin (w.st Z).toD7.R.m) (i' : Fin (w'.st Z').toD7.R.m) (hi : (i : ℕ) = i')
    (k : WeightFamilies.Wt (w.st Z).toD7 ((i : ℕ) + 1)) :
    (∃ k' : WeightFamilies.Wt (w'.st Z').toD7 ((i' : ℕ) + 1), HEq k'.aP k.aP ∧ HEq k'.aM k.aM ∧ k'.n = k.n) ∧
    Measure (GA (w'.st Z').toD7 (Vc (w'.st Z').toD7 i')) = Measure (GA (w.st Z).toD7 (Vc (w.st Z).toD7 i)) ∧
    Measure (GA (w'.st Z').toD7 (Wc (w'.st Z').toD7 i')) = Measure (GA (w.st Z).toD7 (Wc (w.st Z).toD7 i)) := by sorry
