-- Prove2me | Theorems.hex_b9.hex_70.Thm_GlobalTheory_FinPl_LiftExactPf_frame_card
-- name    : GlobalTheory.FinPl.LiftExactPf.frame_card
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T06:36:40.66535+00:00
-- url     : https://prove2.me/theorems/b970610e-3638-5e5d-b490-3ef85629eed8
-- title:
--   Lift Exact Pf: frame card
-- statement:
--   The Lift Exact Pf construction uses the frame card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitLiftExactConstantProof.lean#L12-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SplitLiftExactConstantProof.lean#L12-L22

import Mathlib
import Definitions.hex_45.hex_53.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DoubleCollapse
import Definitions.hex_44.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedThetaLiftCommutesSplitPlaceOperators
import Definitions.hex_b2.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LinearModelSplitPlaceCharacterEquivarianceStatement
import Definitions.hex_01.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_KernelsCommuteExplicitConstStatement
import Definitions.hex_4f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLiftExactConstantProof
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.FinPl GlobalTheory.FinPl.LiftExactPf

theorem GlobalTheory.FinPl.LiftExactPf.frame_card {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {p : SplitPt D k} {S : HSp D} {n : Type} [Fintype n] [DecidableEq n] (α : Frame p S n) :
    Fintype.card n = S.rank := by sorry
