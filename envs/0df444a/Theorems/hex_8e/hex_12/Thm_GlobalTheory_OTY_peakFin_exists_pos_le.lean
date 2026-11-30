-- Prove2me | Theorems.hex_8e.hex_12.Thm_GlobalTheory_OTY_peakFin_exists_pos_le
-- name    : GlobalTheory.OTY.peakFin_exists_pos_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:17:21.228859+00:00
-- url     : https://prove2.me/theorems/8e12b880-f4ab-47a4-a58c-e2e820b059a0
-- title:
--   OTY: peak Fin exists pos le
-- statement:
--   The OTY construction uses the peak Fin exists pos le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeakSectionsFiniteWeightedAtlas.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PeakSectionsFiniteWeightedAtlas.lean#L15-L23

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_81.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PshNormalFrameQuadraticComparisonStatement
import Definitions.hex_cc.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPeakSectionSmallDbarEnergyStatement
import Definitions.hex_7d.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinSumSmoothSectionDbarEnergyLeStatement
import Definitions.hex_99.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PosLowerBoundOnFinset
import Definitions.hex_86.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeakSectionsFiniteWeightedAtlas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.OTY

theorem GlobalTheory.OTY.peakFin_exists_pos_le {Y : Type} (T : Finset Y) (f : Y → ℝ) (hf : ∀ P, 0 < f P) :
    ∃ r : ℝ, 0 < r ∧ ∀ P ∈ T, r ≤ f P := by sorry
