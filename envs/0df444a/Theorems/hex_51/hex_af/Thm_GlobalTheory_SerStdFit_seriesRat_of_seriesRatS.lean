-- Prove2me | Theorems.hex_51.hex_af.Thm_GlobalTheory_SerStdFit_seriesRat_of_seriesRatS
-- name    : GlobalTheory.SerStdFit.seriesRat_of_seriesRatS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:05:55.677153+00:00
-- url     : https://prove2.me/theorems/51af62c5-336e-5c89-959c-33b31085be98
-- title:
--   Ser Std Fit: series Rat of series Rat S
-- statement:
--   The Ser Std Fit construction uses the series Rat of series Rat S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeriesRatOfSeriesRatS.lean#L10-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SeriesRatOfSeriesRatS.lean#L10-L10

import Mathlib
import Definitions.hex_91.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Brauer
import Definitions.hex_cb.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HypothesesX
import Definitions.hex_16.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SeriesRatSOf
import Definitions.hex_96.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SeriesRatOfSeriesRatS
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.Mem.LiteralAutomorphy
open GlobalTheory GlobalTheory.SerStdFit

theorem GlobalTheory.SerStdFit.seriesRat_of_seriesRatS : GlobalTheory.SerStd.SeriesRatS → GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels.SeriesRat := by sorry
