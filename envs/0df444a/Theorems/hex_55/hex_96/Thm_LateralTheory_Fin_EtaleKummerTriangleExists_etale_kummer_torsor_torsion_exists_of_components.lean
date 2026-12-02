-- Prove2me | Theorems.hex_55.hex_96.Thm_LateralTheory_Fin_EtaleKummerTriangleExists_etale_kummer_torsor_torsion_exists_of_components
-- name    : LateralTheory.Fin.EtaleKummerTriangleExists.etale_kummer_torsor_torsion_exists_of_components
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T21:55:01.018421+00:00
-- url     : https://prove2.me/theorems/55966fde-0b7b-5c99-9c17-c58a16b4dd19
-- title:
--   Etale Kummer Triangle Exists: etale kummer torsor torsion exists of components
-- statement:
--   The Etale Kummer Triangle Exists construction uses the etale kummer torsor torsion exists of components property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKummerTorsorRootsOfUnityListTorsionExistsOf.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKummerTorsorRootsOfUnityListTorsionExistsOf.lean#L15-L16

import Definitions.hex_9b.hex_52.Def_Development_EtaleCohomology_TateTwists_MuRootListProductOneSumEtaleLocallyZero
import Definitions.hex_f9.hex_f6.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfRootListsLocally
import Definitions.hex_50.hex_60.Def_Development_EtaleCohomology_TateTwists_MuTwistQuotientEmbedsInUnitTorsorPresheaf
import Definitions.hex_9f.hex_75.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe
import Definitions.hex_5d.hex_ba.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionDegreeZeroInjective
import Definitions.hex_bf.hex_66.Def_Development_EtaleCohomology_TateTwists_EtaleTwistExtendsThroughMonoToResolutionZero
import Definitions.hex_04.hex_75.Def_Development_EtaleCohomology_TateTwists_EtaleKummerTorsorRootsOfUnityListTorsionExistsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleKummerTriangleExists

theorem LateralTheory.Fin.EtaleKummerTriangleExists.etale_kummer_torsor_torsion_exists_of_components : LateralTheory.EtaleFoundations.EtaleKummerSectionsIntoTwistEmbeddingExist := by sorry
