-- Prove2me | Theorems.hex_67.hex_c7.Thm_GlobalTheory_chart_square_presents
-- name    : GlobalTheory.chart_square_presents
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T01:25:56.184484+00:00
-- url     : https://prove2.me/theorems/67c711f3-270f-5628-b5de-b80be7864709
-- title:
--   Global Theory: chart square presents
-- statement:
--   The Global Theory construction uses the chart square presents property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSquareCoordinatesPresentLevels.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChartSquareCoordinatesPresentLevels.lean#L11-L35

import Mathlib
import Definitions.hex_d9.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WittOnFalse
import Definitions.hex_a7.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalCoboundarySmul
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_1f.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowerSeriesPresentationUpToOrderTensorProductStatement
import Definitions.hex_d7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePowerSeriesOfCompatibleSystemStatement
import Definitions.hex_88.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartSquareCoordinatesPresentLevels
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory TensorProduct MvPowerSeries GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Katz
open GlobalTheory

theorem GlobalTheory.chart_square_presents : ∀ (p : ℕ) (k : Type) [CommRing k] (d : ℕ) (G : PDivGroup p k)
    (c : Chart G d), Presents k c.x₂ c.nil₂ ∧ ∀ z : ∀ n, G.A n ⊗[k] G.A n,
      (∀ n, pullbackTwo (G.res n) (z (n + 1)) = z n) → ∃! s, ∀ n, c.ev₂ n s = z n := by sorry
