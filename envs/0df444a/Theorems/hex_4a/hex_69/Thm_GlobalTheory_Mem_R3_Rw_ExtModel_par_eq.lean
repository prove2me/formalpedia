-- Prove2me | Theorems.hex_4a.hex_69.Thm_GlobalTheory_Mem_R3_Rw_ExtModel_par_eq
-- name    : GlobalTheory.Mem.R3.Rw.ExtModel.par_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T09:03:00.99823+00:00
-- url     : https://prove2.me/theorems/4a69ba7b-3926-5511-987b-d91bc9a7daad
-- title:
--   Ext Model: par eq
-- statement:
--   The Ext Model construction uses the par eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroIndexPlacesAdelicDataResizedEq.lean#L71-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/NonzeroIndexPlacesAdelicDataResizedEq.lean#L71-L83

import Mathlib
import Definitions.hex_5f.hex_86.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_CoefAEqOfHeq
import Definitions.hex_c1.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonzeroIndexPlacesAdelicDataResizedEq
import Theorems.hex_db.hex_70.Thm_Formalism_L2_Th1_B_ParO_par_eq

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

theorem GlobalTheory.Mem.R3.Rw.ExtModel.par_eq (h : Enl B B') :
    HEq (fun W : HSp (w'.st Z').toD7 => parAt W (w'.st Z').toD7.what₂.embLL) (fun W : HSp (w.st Z).toD7 => parAt W (w.st Z).toD7.what₂.embLL) := by sorry
