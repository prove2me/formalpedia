-- Prove2me | Theorems.hex_da.hex_50.Thm_UpperTheory_Gal_Spc_auxiliary_prime_holds
-- name    : UpperTheory.Gal.Spc.auxiliary_prime_holds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T01:27:56.070312+00:00
-- url     : https://prove2.me/theorems/da50e18e-bcf5-51c3-9351-ea44718943da
-- title:
--   Spc: auxiliary prime holds
-- statement:
--   The Spc construction uses the auxiliary prime holds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/AuxiliaryInertOddPrime.lean#L92-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ScalarCommutation/AuxiliaryInertOddPrime.lean#L92-L145

import Mathlib
import Definitions.hex_e7.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_ExistsIdempotentHeckeOperatorWithRegularSupportAlt
import Definitions.hex_9d.hex_15.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_GeometricFlagBases_PrimeLevelLocalization_PDatEx
import Definitions.hex_d7.hex_0a.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_AlgebraEquivSetup_PPerfCof
import Definitions.hex_c8.hex_01.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsPlace
import Definitions.hex_ee.hex_76.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ScalarCommutation_AuxiliaryInertOddPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain UpperTheory.Gal.W2.Seed UpperTheory.Gal.Int.Geo
open UpperTheory.Gal.CertificateRingHomMap (Plc)

theorem UpperTheory.Gal.Spc.auxiliary_prime_holds :
    UpperTheory.Gal.Spc.AuxiliaryInertOddPrime := by sorry
