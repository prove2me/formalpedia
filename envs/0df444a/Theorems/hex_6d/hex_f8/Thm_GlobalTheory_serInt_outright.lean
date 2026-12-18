-- Prove2me | Theorems.hex_6d.hex_f8.Thm_GlobalTheory_serInt_outright
-- name    : GlobalTheory.serInt_outright
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T02:09:07.607144+00:00
-- url     : https://prove2.me/theorems/6df8add2-a64d-51df-a96f-45685c83c4bc
-- title:
--   Global Theory: ser Int outright
-- statement:
--   The Global Theory construction uses the ser Int outright property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaSeriesIntegralUniformPrimePower.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ThetaSeriesIntegralUniformPrimePower.lean#L9-L11

import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_17.hex_4f.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistSeries
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SerIntAtOfSeriesRat
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedDescentIntegralFormsTowerCoverStatement
import Definitions.hex_ee.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ThetaSeriesIntegralUniformPrimePower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory

theorem GlobalTheory.serInt_outright : GlobalTheory.IndefiniteRowSideFullHecke.TwistSeries.SerInt := by sorry
