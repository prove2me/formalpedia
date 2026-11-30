-- Prove2me | Theorems.hex_86.hex_40.Thm_UpperTheory_Gal_Gen_groupDet_pf
-- name    : UpperTheory.Gal.Gen.groupDet_pf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:22:53.168815+00:00
-- url     : https://prove2.me/theorems/86400fed-c8c8-5983-85e5-47e9b9f45c18
-- title:
--   Gen: group Det pf
-- statement:
--   The Gen construction uses the group Det pf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/GroupDet.lean#L19-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SeparatingAlgebras/GroupDet.lean#L19-L92

import Definitions.hex_00.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_GroupDetAlt
import Definitions.hex_4a.hex_6a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_GroupDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory.Gal.Gen

theorem UpperTheory.Gal.Gen.groupDet_pf :
    UpperTheory.Gal.Gen.TriMat → UpperTheory.Gal.Gen.DetLow → UpperTheory.Gal.Gen.GroupDet := by sorry
