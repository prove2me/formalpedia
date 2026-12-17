-- Prove2me | Theorems.hex_99.hex_c5.Thm_GlobalTheory_BigOn_indefinitePoint_splitPartContent_eq_forcedContent
-- name    : GlobalTheory.BigOn.indefinitePoint_splitPartContent_eq_forcedContent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:55:51.763954+00:00
-- url     : https://prove2.me/theorems/99c54a44-c3a2-5f0e-9a4c-6293dff3afd8
-- title:
--   Big On: indefinite Point split Part Content eq forced Content
-- statement:
--   The Big On construction uses the indefinite Point split Part Content eq forced Content property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricFromPageEstimate.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeometricFromPageEstimate.lean#L28-L32

import Mathlib
import Definitions.hex_f0.hex_a9.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SingleIndexPlacesAreTwisted
import Definitions.hex_ec.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunsHoldOfTies
import Definitions.hex_67.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeavesSupSpanData
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasIndexBoundOfRuns
import Definitions.hex_3f.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NumOfFjEqOfRecord
import Definitions.hex_6a.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeafDepthAllRecord
import Definitions.hex_ef.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondLinkOfWeightRowsStatement
import Definitions.hex_a5.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RunNumericalConditionsHoldAlongFamilyStatement
import Definitions.hex_3f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeometricFromPageEstimate
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_d8.hex_02.Thm_GlobalTheory_KeyKa_KoszulEx_Resolves_ex
import Theorems.hex_d1.hex_4d.Thm_UpperTheory_MUQ_num

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx Formalism.IndefR.FWT
open GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.OntoChain GlobalTheory.RealIndexBound GlobalTheory.OnTies
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.BigOn
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts}
  {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}

theorem GlobalTheory.BigOn.indefinitePoint_splitPartContent_eq_forcedContent (p : PtAt ex Csz) (C CH : ℝ) :
    Formalism.L2.Indef.Tree.DepthCond.ContentEqualsDatumContent ((R2 p).num (F2 p) C CH) (GlobalTheory.RunDepth.numOf D L) (fun j : Fin D.R.m => (j : ℕ) + 1) := by sorry
