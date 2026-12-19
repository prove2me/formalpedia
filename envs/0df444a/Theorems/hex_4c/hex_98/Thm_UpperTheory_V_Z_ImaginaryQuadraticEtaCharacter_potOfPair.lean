-- Prove2me | Theorems.hex_4c.hex_98.Thm_UpperTheory_V_Z_ImaginaryQuadraticEtaCharacter_potOfPair
-- name    : UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.potOfPair
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-19T02:48:20.356879+00:00
-- url     : https://prove2.me/theorems/4c98b6d3-69bb-5bec-b617-8a1b6e8d7b9b
-- title:
--   Imaginary Quadratic Eta Character: pot Of Pair
-- statement:
--   The Imaginary Quadratic Eta Character construction uses the pot Of Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/PotOfPair.lean#L241-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/LeviSmoothLocalization/PrincipalSeriesMatching/PotOfPair.lean#L241-L267

import Definitions.hex_de.hex_c2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PotOfPair
import Definitions.hex_e5.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_PotOfFlag
import Definitions.hex_60.hex_9b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_QuadraticExtensions_IneConj
import Definitions.hex_c1.hex_ad.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_LeviSmoothLocalization_PrincipalSeriesMatching_PotOfPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter UpperTheory.V.Af
open scoped Pointwise

theorem UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.potOfPair :
    UpperTheory.V.Z.ImaginaryQuadraticEtaCharacter.PotOfPair := by sorry
