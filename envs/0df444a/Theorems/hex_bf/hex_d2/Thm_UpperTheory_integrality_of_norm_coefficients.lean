-- Prove2me | Theorems.hex_bf.hex_d2.Thm_UpperTheory_integrality_of_norm_coefficients
-- name    : UpperTheory.integrality_of_norm_coefficients
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-18T16:03:43.822639+00:00
-- url     : https://prove2.me/theorems/bfd2703e-6b34-5ce6-b7ad-881435675119
-- title:
--   Upper Theory: integrality of norm coefficients
-- statement:
--   The Upper Theory construction uses the integrality of norm coefficients property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IntegralityOfNormCoefficients.lean#L42-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/IntegralityOfNormCoefficients.lean#L42-L65

import Definitions.hex_c8.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_AdjointLowWeight_SymmetricCubeSymplecticSimilitude
import Definitions.hex_be.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CoefSup
import Definitions.hex_3b.hex_a3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ScNorm
import Definitions.hex_dd.hex_a7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_CoefficientsOfField
import Definitions.hex_81.hex_99.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_IntegralityOfNormCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3

theorem UpperTheory.integrality_of_norm_coefficients :
    UpperTheory.V.Sd.S3.CoefEx := by sorry
