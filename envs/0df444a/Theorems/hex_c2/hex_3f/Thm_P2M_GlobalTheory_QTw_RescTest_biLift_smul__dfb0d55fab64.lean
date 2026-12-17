-- Prove2me | Theorems.hex_c2.hex_3f.Thm_P2M_GlobalTheory_QTw_RescTest_biLift_smul__dfb0d55fab64
-- name    : P2M_GlobalTheory_QTw_RescTest_biLift_smul__dfb0d55fab64
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T05:44:13.741991+00:00
-- url     : https://prove2.me/theorems/c23f99a6-3168-5c5e-ac17-328e98143863
-- title:
--   P2 M Global Theory QTw Resc Test bi Lift smul  dfb0d55fab64: P2 M Global Theory QTw Resc Test bi Lift smul  dfb0d55fab64
-- statement:
--   The P2 M Global Theory QTw Resc Test bi Lift smul  dfb0d55fab64 construction uses the P2 M Global Theory QTw Resc Test bi Lift smul  dfb0d55fab64 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/CombSmulLeft.lean#L69-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/CombSmulLeft.lean#L69-L82

import Mathlib
import Definitions.hex_bd.hex_2e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RescOne
import Definitions.hex_40.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HandBFSmul
import Definitions.hex_6f.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_CombSmulLeft
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.QPl GlobalTheory.FinPl
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.QTw GlobalTheory.QTw.RescTest
variable {D : D7} {c : Comm D} {t : Tup c}

theorem P2M_GlobalTheory_QTw_RescTest_biLift_smul__dfb0d55fab64 {A S A' : HSp D} (oma : Om A S) (omb : Om S A') (vA : Vol A) (vS : Vol S) (φ : GA D A → ℂ) (a : ℂ)
    (C : WO A S → WO S A' → ℂ) : biLift oma omb vA vS φ (a • C) = a • biLift oma omb vA vS φ C := by sorry

alias «GlobalTheory».«QTw».«RescTest».«biLift_smul'» := P2M_GlobalTheory_QTw_RescTest_biLift_smul__dfb0d55fab64
