-- Prove2me | Theorems.hex_b0.hex_4c.Thm_GlobalTheory_GoodLat_Road_finVol_kapRec
-- name    : GlobalTheory.GoodLat.Road.finVol_kapRec
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:07:11.900387+00:00
-- url     : https://prove2.me/theorems/b04cbd5d-f260-57e5-b5f8-08c834e0180c
-- title:
--   Road: fin Vol kap Rec
-- statement:
--   The Road construction uses the fin Vol kap Rec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L52-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L52-L54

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

theorem GlobalTheory.GoodLat.Road.finVol_kapRec {D : D7} {V : TH.HSp D} (h : FinVol (D := D) V) : FinVol (D := kapRec D) V := by sorry
