-- Prove2me | Theorems.hex_bc.hex_9d.Thm_GlobalTheory_VacCyclic_fin_add
-- name    : GlobalTheory.VacCyclic.fin_add
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T12:53:36.609903+00:00
-- url     : https://prove2.me/theorems/bc9d4084-bd6a-5559-89fb-9e33184e75ed
-- title:
--   Vac Cyclic: fin add
-- statement:
--   The Vac Cyclic construction uses the fin add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VacuumMemSpanHeisenbergTranslatesOfNeZero.lean#L60-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/VacuumMemSpanHeisenbergTranslatesOfNeZero.lean#L60-L66

import Mathlib
import Definitions.hex_f2.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ChainStepsAreGridArrows
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_8d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumMemSpanHeisenbergTranslatesOfNeZero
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
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.VacCyclic

theorem GlobalTheory.VacCyclic.fin_add {D : D7} {S T : HSp D} {a b : WO S T} (ha : a.map (infPart D) = 0) (hb : b.map (infPart D) = 0) :
    (a + b).map (infPart D) = 0 := by sorry
