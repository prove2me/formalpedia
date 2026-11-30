-- Prove2me | Theorems.hex_55.hex_51.Thm_Formalism_MainNotions_G_CountingStatementReduction_final_num
-- name    : Formalism.MainNotions.G.CountingStatementReduction.final_num
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:31:54.142246+00:00
-- url     : https://prove2.me/theorems/5551d05c-e438-5063-81ad-cbfe61058758
-- title:
--   Counting Statement Reduction: final num
-- statement:
--   The Counting Statement Reduction construction uses the final num property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1685-L1696
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L1685-L1696

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory MvPolynomial Finset
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.final_num (a m s p : ℝ) (ha : 1 ≤ a) (hm : 4 ≤ m) (hs0 : 0 ≤ s) (hs : 2 * s + 2 ≤ m) (hp : (m + 1) ^ 2 ≤ p) :
    2 * ((2 * s + 1) * (2 * a + s * (a / 10) + 2 * (2 * a) * s + a / 10)) + m ≤ p ^ 2 * (8 * a + m) ^ 2 := by sorry
