-- Prove2me | Theorems.hex_b1.hex_d7.Thm_UpperTheory_Gal_Int_Geo_Pl_goodOf_of
-- name    : UpperTheory.Gal.Int.Geo.Pl.goodOf_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:15:38.355188+00:00
-- url     : https://prove2.me/theorems/b1d7c9ae-de64-5625-b288-f214e47be366
-- title:
--   Pl: good Of of
-- statement:
--   The Pl construction uses the good Of of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/PrimeLevelLocalization/PGoodOf.lean#L101-L153
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IntegralStructures/GeometricFlagBases/PrimeLevelLocalization/PGoodOf.lean#L101-L153

import Definitions.hex_88.hex_34.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_StGood
import Definitions.hex_38.hex_e1.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_PGoodOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UPel.HT GlobalTheory.LKTrip GlobalTheory.LKGeo
open UpperTheory.Gal.CertificateRingHomMap (GUf Plc)
open UpperTheory.Gal.W2.Seed (Arith Setup)
open UpperTheory.Gal.Int.Geo UpperTheory.Gal.Int.Geo.Pl
open UpperTheory.Gal.Int.Geo.Pl.GoodPlacesAlt

theorem UpperTheory.Gal.Int.Geo.Pl.goodOf_of :
    LevBasic → TjOK → ProjLev → GoodOf := by sorry
