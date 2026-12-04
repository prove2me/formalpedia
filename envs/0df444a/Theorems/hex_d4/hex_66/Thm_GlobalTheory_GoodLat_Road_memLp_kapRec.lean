-- Prove2me | Theorems.hex_d4.hex_66.Thm_GlobalTheory_GoodLat_Road_memLp_kapRec
-- name    : GlobalTheory.GoodLat.Road.memLp_kapRec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:00:56.124081+00:00
-- url     : https://prove2.me/theorems/d4669f3f-c361-589a-b546-96bb29448429
-- title:
--   Road: mem Lp kap Rec
-- statement:
--   The Road construction uses the mem Lp kap Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L56-L58

import Mathlib
import Definitions.hex_7d.hex_aa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspLatticeAnyLevel
import Definitions.hex_8e.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SupremumLattice
import Definitions.hex_45.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LMLatOfLIntegral
import Definitions.hex_dd.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MLatAnyLevelOfFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GoodLat GlobalTheory.GoodLat.Road
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.IndefR.Arith Formalism.IndefR.FWT
open GlobalTheory.IndefiniteRowSideFullHecke.GoodBasisCentralIdempotents GlobalTheory.IndefiniteRowSideFullHecke.SupremumLattice

theorem GlobalTheory.GoodLat.Road.memLp_kapRec {D : D7} {V : TH.HSp D} {φ : AutQ (D := D) V → ℂ}
    (h : MeasureTheory.MemLp φ 2 (muQ1 (D := D) V)) : MeasureTheory.MemLp φ 2 (muQ1 (D := kapRec D) V) := by sorry
