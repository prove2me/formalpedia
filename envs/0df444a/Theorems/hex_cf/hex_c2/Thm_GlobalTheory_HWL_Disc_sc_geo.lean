-- Prove2me | Theorems.hex_cf.hex_c2.Thm_GlobalTheory_HWL_Disc_sc_geo
-- name    : GlobalTheory.HWL.Disc.sc_geo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T04:11:19.83742+00:00
-- url     : https://prove2.me/theorems/cfc21200-0a6a-418e-95b9-49dfe8c31316
-- title:
--   Disc: sc geo
-- statement:
--   The Disc construction uses the sc geo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L169-L169
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/CompleteSpaceFinExt.lean#L169-L169

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_86.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompleteSpaceFinExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.Disc
open PowerSeries Filter Finset
open scoped PowerSeries.WithPiTopology
variable {K : Type} [NormedField K]
variable [IsUltrametricDist K]
variable [CompleteSpace K]
omit [IsUltrametricDist K] [CompleteSpace K]

theorem GlobalTheory.HWL.Disc.sc_geo : SC (geo K) := by sorry
