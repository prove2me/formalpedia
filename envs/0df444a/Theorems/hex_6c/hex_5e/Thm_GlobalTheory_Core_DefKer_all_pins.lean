-- Prove2me | Theorems.hex_6c.hex_5e.Thm_GlobalTheory_Core_DefKer_all_pins
-- name    : GlobalTheory.Core.DefKer.all_pins
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T11:49:31.486086+00:00
-- url     : https://prove2.me/theorems/6c5eb034-751b-53d3-a2e8-6f4e45ab73e7
-- title:
--   Def Ker: all pins
-- statement:
--   The Def Ker construction uses the all pins property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsKerTie.lean#L53-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsKerTie.lean#L53-L75

import Mathlib
import Definitions.hex_88.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsBIffCoreB
import Definitions.hex_46.hex_f0.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsTrueWith
import Definitions.hex_db.hex_90.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_BuiltCols
import Definitions.hex_d7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KerEntTiedWithEnt
import Definitions.hex_20.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelEntriesCompatibleTrueColumns
import Definitions.hex_db.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KernelChoicesStandardTrueColumns
import Definitions.hex_25.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnfIsAllOfSame
import Definitions.hex_f2.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ErrXSPiAndVal
import Definitions.hex_18.hex_72.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsStdFStdLvC
import Definitions.hex_9f.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsKerTie
import Theorems.hex_ba.hex_f1.Thm_Formalism_BasicNotions_DGamMink_chTw
import Theorems.hex_f0.hex_1d.Thm_Formalism_BranchingDeterminantCap_VacLev_sharp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.Core.DefKer.all_pins {B : Base} {X : PreX B.toPre} (I : TC B X) (hOk : I.Ok) (hP : TC.Pins B X) (hTw : I.IsTw) (l : I.Laws)
    (Z : TC.Later B (I.cols l))
    {L : SizeData₂ (I.rec7 l Z)} {hT : GatTies (I.rec7 l Z)} {Gi : G.Inst (I.rec7 l Z) L} {Gl : G.LatInst (I.rec7 l Z)} {K : G.Consts}
    {Y : DivX (I.rec7 l Z)} {cX : ExtraC} (ex : Extra (I.rec7 l Z) L hT Gi Gl K Y cX)
    (O : ∀ u a, GL3Theta.LiftObj (I.rec7 l Z) ((I.rec7 l Z).chTw u a)) (E : KerEnt (I.rec7 l Z) Y ex.tw) (hQ : I.QpIs Y.Qp)
    (hO : I.StdO l Z Y.Qp O) (hU : ∀ u a i, i < B.R.m → UnfIsAll (O u a) i) (hE : EntOk E O)
    (hS : ∀ u w h, ThAtServed (ex.ker u w h) E)
    (hC : ∃ (Pl : Examples₂.EntPl (I.rec7 l Z)) (Bs : PlaceMatrixFamily (I.rec7 l Z)) (h : KerEntHyp Pl O Bs Y ex.tw), E = kerEntC Pl O Bs h)
    (hpi : ex.errX.piT = X.piT) :
    ∃ t : KerEntTied ex, I.StdKer l Z t ∧ GlobalTheory.Pdv.StdRd I l Z t ∧ GlobalTheory.Pdv.IsEntC t ∧ t.Adapted ∧ t.TopPinned ∧ t.AAUnit ∧ t.UnfAll ∧
      t.ChTie ∧ t.MemSideU ∧ t.MtTwTie ∧ ∀ a, (t.cst a).sharp = true := by sorry
