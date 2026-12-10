-- Prove2me | Theorems.hex_d3.hex_0a.Thm_GlobalTheory_PairLift_liftsCuspidal_of_functoriality
-- name    : GlobalTheory.PairLift.liftsCuspidal_of_functoriality
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:41:48.407718+00:00
-- url     : https://prove2.me/theorems/d30a5ac8-d06a-5950-997e-4fd6685a28b1
-- title:
--   Pair Lift: lifts Cuspidal of functoriality
-- statement:
--   The Pair Lift construction uses the lifts Cuspidal of functoriality property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftsCuspidalOfFunctoriality.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LiftsCuspidalOfFunctoriality.lean#L10-L15

import Mathlib
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_52.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CuspAlongOfPairLifts
import Definitions.hex_ba.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsRealDiscreteSeriesDataThetaPropertiesStatement
import Definitions.hex_c3.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ThetaPairAnalyticHypothesesOfDiscreteSeriesStatement
import Definitions.hex_1b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LiftsCuspidalOfFunctoriality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PairLift

theorem GlobalTheory.PairLift.liftsCuspidal_of_functoriality (hD : GlobalTheory.Published.DiscreteSeriesCover) (hH : GlobalTheory.Published.HarishChandraModules)
    (hC : GlobalTheory.Published.CuspRapidDecay) (hW : GlobalTheory.Published.CasselmanWallach) : GlobalTheory.IndefiniteRowSideFullHecke.CuspAlongSmoothLifts.LiftsCuspidal := by sorry
