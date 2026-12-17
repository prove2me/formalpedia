-- Prove2me | Theorems.hex_d0.hex_ea.Thm_GlobalTheory_Mem_Top_DivRec_qpIs_qpSet
-- name    : GlobalTheory.Mem.Top.DivRec.qpIs_qpSet
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:54:25.618727+00:00
-- url     : https://prove2.me/theorems/d0ea856c-37f2-5253-9b11-1ffd550c9e78
-- title:
--   Div Rec: qp Is qp Set
-- statement:
--   The Div Rec construction uses the qp Is qp Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupPinsOfMuIsW.lean#L170-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TupPinsOfMuIsW.lean#L170-L172

import Mathlib
import Definitions.hex_a2.hex_2d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__IsPrincipalMapOfAlgHom_99e15ce9d6e304c2
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_1e.hex_aa.Def_Development_AbelianVarietyTheory_PublishedTheorems_WeberRayClassFields_WeberRayFieldSt
import Definitions.hex_f0.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ThetaChr
import Definitions.hex_a0.hex_68.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OverIx
import Definitions.hex_5b.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyFiniteTypeIndexOfRowsPos
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_50.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RamifiedRationalPrimesOfTupleBaseTupleEqEmpty
import Definitions.hex_79.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ToIntBijective
import Definitions.hex_14.hex_9d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MapSeqIndAll
import Definitions.hex_11.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupPinsOfMuIs
import Definitions.hex_f9.hex_6f.Def_Formalism_LocalRingCardinality_SpanPowerMembership_DivXExample
import Definitions.hex_3c.hex_4b.Def_Formalism_LocalToGlobal_LatticeGeometry_Inhabited
import Definitions.hex_07.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_QpIsQpSet
import Definitions.hex_84.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TupPinsOfMuIsW
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_a8.hex_c0.Thm_GlobalTheory_Mem_Top_Bl_QpIsOf_qpIs_qpSet

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.DivRec
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl
  NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {B : Base} {f : Fr B.toPre} {T : TwDat B}

theorem GlobalTheory.Mem.Top.DivRec.qpIs_qpSet (w : ColW B f T) (pin : ColPin w) (Z : w.Lt) {nch : NChoice (w.D Z)}
    (tp : TupTied (w.D Z) (TC.cf w.I w.l Z) nch) (hxi : tp.xi = w.I.xi) (hp : GlobalTheory.Mem.HD.TupPins tp) :
    TC.QpIs w.I (GlobalTheory.Mem.HD.ReQ.qpSet tp) := by sorry
