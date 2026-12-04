-- Prove2me | Theorems.hex_d4.hex_70.Thm_GlobalTheory_GoodLat_Road_cuspL2_congr_core_of_lawsM
-- name    : GlobalTheory.GoodLat.Road.cuspL2_congr_core_of_lawsM
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:06:25.849158+00:00
-- url     : https://prove2.me/theorems/d47007b4-75bd-5de1-bd54-efe62a9f1595
-- title:
--   Road: cusp L2 congr core of laws M
-- statement:
--   The Road construction uses the cusp L2 congr core of laws M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L84-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MLatAnyLevelOfFullLattice.lean#L84-L88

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

theorem GlobalTheory.GoodLat.Road.cuspL2_congr_core_of_lawsM {D : D7} {T : Core D} (h : LawsM T) (j : ℕ) (hj : InR D j) (σ : T.Q.c.F →+* ℂ)
    (hσ : GoodEmb T.Q.c σ) (h' : CuspL2 (D := kapRec D) (T.U j) σ (T.V j σ) (T.dict j σ) (T.mu j σ)) :
    L2DefiniteCuspForms (D := kapRec D) (T.U j) σ (T.V j σ) (T.dict j σ) (T.mu j σ) h' := by sorry
