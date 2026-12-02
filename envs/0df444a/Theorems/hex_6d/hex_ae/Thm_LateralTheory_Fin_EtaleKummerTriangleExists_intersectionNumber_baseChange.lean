-- Prove2me | Theorems.hex_6d.hex_ae.Thm_LateralTheory_Fin_EtaleKummerTriangleExists_intersectionNumber_baseChange
-- name    : LateralTheory.Fin.EtaleKummerTriangleExists.intersectionNumber_baseChange
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T17:11:40.846061+00:00
-- url     : https://prove2.me/theorems/6dae5661-12d0-58da-aa46-4a8a86e0c5c8
-- title:
--   Etale Kummer Triangle Exists: intersection Number base Change
-- statement:
--   The Etale Kummer Triangle Exists construction uses the intersection Number base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKummerTorsorRootsOfUnityListTorsionExistsOf.lean#L21-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/EtaleKummerTorsorRootsOfUnityListTorsionExistsOf.lean#L21-L21

import Definitions.hex_9b.hex_52.Def_Development_EtaleCohomology_TateTwists_MuRootListProductOneSumEtaleLocallyZero
import Definitions.hex_f9.hex_f6.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistQuotientOfRootListsLocally
import Definitions.hex_50.hex_60.Def_Development_EtaleCohomology_TateTwists_MuTwistQuotientEmbedsInUnitTorsorPresheaf
import Definitions.hex_9f.hex_75.Def_Development_EtaleCohomology_TateTwists_ExistsEtaleMonoMuTwistIntoTorsorSheafOfMuQuotientAndPreshe
import Definitions.hex_5d.hex_ba.Def_Development_EtaleCohomology_TateTwists_EtaleInjectiveResolutionDegreeZeroInjective
import Definitions.hex_bf.hex_66.Def_Development_EtaleCohomology_TateTwists_EtaleTwistExtendsThroughMonoToResolutionZero
import Definitions.hex_04.hex_75.Def_Development_EtaleCohomology_TateTwists_EtaleKummerTorsorRootsOfUnityListTorsionExistsOf
import Theorems.hex_f0.hex_70.Thm_LateralTheory_Fin_EtaleLocalPropertyBasicClosure_intersectionNumber_baseChange
import Theorems.hex_40.hex_3a.Thm_LateralTheory_Fin_EtalePrimitiveRootsExistLocally_intersectionNumber_baseChange
import Theorems.hex_9a.hex_af.Thm_LateralTheory_Fin_PrimitiveRootsOfUnityBasicIdentities_intersectionNumber_baseChange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.Fin LateralTheory.Fin.EtaleKummerTriangleExists

theorem LateralTheory.Fin.EtaleKummerTriangleExists.intersectionNumber_baseChange : LateralTheory.EtaleFoundations.EtaleKummerTriangleExists := by sorry
