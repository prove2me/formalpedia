-- Prove2me | Theorems.hex_79.hex_d1.Thm_GlobalTheory_Core_Diag_gammaRange_of_sizeHypotheses
-- name    : GlobalTheory.Core.Diag.gammaRange_of_sizeHypotheses
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T01:15:49.764428+00:00
-- url     : https://prove2.me/theorems/79d12d00-d526-5d5c-9a45-9006e2e8e393
-- title:
--   Diag: gamma Range of size Hypotheses
-- statement:
--   The Diag construction uses the gamma Range of size Hypotheses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/GammaRangeOfSizeHypotheses.lean#L64-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/LatticeFrames/GammaRangeOfSizeHypotheses.lean#L64-L72

import Mathlib
import Definitions.hex_2a.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_DiagAtScale
import Definitions.hex_82.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_RowsPtAt
import Definitions.hex_05.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_GammaRangeOfSizeHypotheses
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f2.hex_a1.Thm_Formalism_NormUnitaryCountingLemmas_Final_cb
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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

theorem GlobalTheory.Core.Diag.gammaRange_of_sizeHypotheses {D : D7} {large₂ : SizeData₂ D} {C' Cl Cg cb Cu cT CT : ℝ} (h1 : 1 ≤ large₂.CGam)
    (h : StandingHypotheses D large₂ C' Cl Cg cb Cu cT CT) : GamRange D large₂.sc.L := by sorry
