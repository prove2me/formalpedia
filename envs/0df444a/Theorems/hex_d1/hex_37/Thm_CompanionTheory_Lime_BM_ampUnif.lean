-- Prove2me | Theorems.hex_d1.hex_37.Thm_CompanionTheory_Lime_BM_ampUnif
-- name    : CompanionTheory.Lime.BM.ampUnif
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T15:16:47.045933+00:00
-- url     : https://prove2.me/theorems/d137dd28-e644-5c9d-95e5-6ecb6173b0cb
-- title:
--   BM: amp Unif
-- statement:
--   The BM construction uses the amp Unif property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/UniqGapOfBmu.lean#L18-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/LocalBesselUniqueness/BesselModels/UniqGapOfBmu.lean#L18-L20

import Definitions.hex_f6.hex_21.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_WuFinal
import Definitions.hex_22.hex_d1.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_AmplitudeOrbitalIntegral
import Definitions.hex_43.hex_86.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_BesselSchurOfDec
import Definitions.hex_51.hex_1d.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_MultiplicityOneUnitaryBranchingOfUniqGap
import Definitions.hex_1e.hex_e7.Def_CompanionTheory_AutomorphicTheory_BesselOrbitBounds_BesselMapUniqueness_BesselMapUniqGap
import Definitions.hex_b8.hex_cd.Def_CompanionTheory_AutomorphicTheory_RankOneTori_KDense
import Definitions.hex_6f.hex_12.Def_CompanionTheory_AutomorphicTheory_LocalBesselUniqueness_BesselModels_UniqGapOfBmu
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CompanionTheory CompanionTheory.Lime CompanionTheory.Lime.BM

theorem CompanionTheory.Lime.BM.ampUnif (h : CompanionTheory.Bmu.BesselMapUniqGap) : Formalism.MainNotions.S.Pv.LemmaJ.AmpUnif := by sorry
