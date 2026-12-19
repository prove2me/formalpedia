-- Prove2me | Theorems.hex_c4.hex_67.Thm_UpperTheory_Gal_InertialTypesAlt_L_finTrace_holds
-- name    : UpperTheory.Gal.InertialTypesAlt.L.finTrace_holds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-19T04:16:01.38716+00:00
-- url     : https://prove2.me/theorems/c4673cc9-98ef-509b-929c-8049dfc951e3
-- title:
--   L: fin Trace holds
-- statement:
--   The L construction uses the fin Trace holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/ElemPairJHolds.lean#L14-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RegularSemisimpleFibres/FrobeniusLocalPairs/ElemPairJHolds.lean#L14-L15

import Definitions.hex_37.hex_6b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_ElemPair
import Definitions.hex_63.hex_23.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_ElemPairJ
import Definitions.hex_da.hex_85.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_InflTrace
import Definitions.hex_61.hex_45.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FinTrace
import Definitions.hex_66.hex_e7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_RamOne
import Definitions.hex_df.hex_46.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FinAct
import Definitions.hex_63.hex_03.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_InflFacts
import Definitions.hex_cc.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_FrobFacts
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RegularSemisimpleFibres_FrobeniusLocalPairs_ElemPairJHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperTheory UpperTheory.Gal UpperTheory.Gal.InertialTypesAlt UpperTheory.Gal.InertialTypesAlt.L

theorem UpperTheory.Gal.InertialTypesAlt.L.finTrace_holds (h : GlobalTheory.DZA.InflMatching) (h₁ : G.VarEx) (h₂ : G.VarTrace) (h₃ : G.NormInt) : FinTrace := by sorry
