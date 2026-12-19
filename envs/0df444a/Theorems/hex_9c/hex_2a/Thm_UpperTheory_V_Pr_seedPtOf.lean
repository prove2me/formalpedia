-- Prove2me | Theorems.hex_9c.hex_2a.Thm_UpperTheory_V_Pr_seedPtOf
-- name    : UpperTheory.V.Pr.seedPtOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T16:50:48.530006+00:00
-- url     : https://prove2.me/theorems/9c2acbd5-0687-55ef-a35e-7d1d388c86bb
-- title:
--   Pr: seed Pt Of
-- statement:
--   The Pr construction uses the seed Pt Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SeedPtOf.lean#L279-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CurveDVRSpecialization/SeedPtOf.lean#L279-L282

import Definitions.hex_9d.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_EveryPointSatisfiesFrameCondition
import Definitions.hex_a7.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_LocCFTAll
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e3.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeilGroupCharacters_ExistsDeterminantPairOverAlgebraicIntegers
import Definitions.hex_3b.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ScNorm
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_fb.hex_ca.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_ShapeFacts
import Definitions.hex_74.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_UniversalMapsPointOfPolarizedFlaggedRep
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_ExistsFrameFactorizationOfTrivialOnInertia
import Definitions.hex_12.hex_f6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_DiagonalCharactersRegularAlgebraicOfInertiaWeigh
import Definitions.hex_9e.hex_9f.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_EqOneOfNear
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CurveDVRSpecialization_SeedPtOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp IsLocalRing UpperTheory.V UpperTheory.V.HV UpperTheory.V.U3 UpperTheory.V.Base UpperTheory.V.Af UpperTheory.V.Pr
open Polynomial
open scoped Matrix
set_option linter.overlappingInstances false

theorem UpperTheory.V.Pr.seedPtOf :
    GlobalTheory.Published.GlobalArtinReciprocity → UpperTheory.V.Pr.SeedPtOf := by sorry
