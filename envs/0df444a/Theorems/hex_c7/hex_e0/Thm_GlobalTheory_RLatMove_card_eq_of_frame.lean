-- Prove2me | Theorems.hex_c7.hex_e0.Thm_GlobalTheory_RLatMove_card_eq_of_frame
-- name    : GlobalTheory.RLatMove.card_eq_of_frame
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:13:54.461067+00:00
-- url     : https://prove2.me/theorems/c7e04c90-87b6-5ff2-8aac-f71519675f26
-- title:
--   RLat Move: card eq of frame
-- statement:
--   The RLat Move construction uses the card eq of frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MoveMain.lean#L24-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MoveMain.lean#L24-L36

import Mathlib
import Definitions.hex_d8.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsNormalFr
import Definitions.hex_b1.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_FrameTopAlt
import Definitions.hex_98.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RatioOKOfRootOfUnity
import Definitions.hex_f2.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ChainParSucc
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_bb.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__WeilRepresentationUnitaryPair_ea616377c41c0a47
import Definitions.hex_ea.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsBasePointCarryingLatticeAndFramesStatement
import Definitions.hex_84.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SymLevelTestFunctionsAgreeRationalPoints
import Definitions.hex_63.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeFrameChainStatement
import Definitions.hex_37.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPlacesUnderInjectiveStatement
import Definitions.hex_f6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeCompletionEqOfLocalAgreementStatement
import Definitions.hex_91.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeEqOfSplitPlaceFrameSpanStatement
import Definitions.hex_a8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MoveMain
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.StepData GlobalTheory.SymChain GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.MiTop GlobalTheory.Fam ValuativeRel
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RLatMove

theorem GlobalTheory.RLatMove.card_eq_of_frame {k : Type} [Field k] {n : ℕ} {Y : Type} [Fintype Y] [DecidableEq Y]
    (F : Frame k n Y) : Fintype.card Y = n := by sorry
