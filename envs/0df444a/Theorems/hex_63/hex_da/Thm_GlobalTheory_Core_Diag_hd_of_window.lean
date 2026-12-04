-- Prove2me | Theorems.hex_63.hex_da.Thm_GlobalTheory_Core_Diag_hd_of_window
-- name    : GlobalTheory.Core.Diag.hd_of_window
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:06:33.848668+00:00
-- url     : https://prove2.me/theorems/63dabbb7-bfa8-5d11-a792-58cb5f860154
-- title:
--   Diag: hd of window
-- statement:
--   The Diag construction uses the hd of window property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/GammaRangeOfSizeHypotheses.lean#L84-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/GammaRangeOfSizeHypotheses.lean#L84-L86

import Mathlib
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagAtScale
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.PackageTie2
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Diag

theorem GlobalTheory.Core.Diag.hd_of_window {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
    (h : Cnt.Hyp0 D large₂ C' Cl Cg cb Cu cT CT C0) (tf : TFrameAt D) : HD D large₂.sc.L C' Cl Cg cb Cu cT CT := by sorry
