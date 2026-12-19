-- Prove2me | Theorems.hex_78.hex_aa.Thm_UpperTheory_theta_unramified_of_kills_roots_of_unity
-- name    : UpperTheory.theta_unramified_of_kills_roots_of_unity
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T16:34:40.723175+00:00
-- url     : https://prove2.me/theorems/78aae1a9-1e0c-5f7c-acfb-427d17c59480
-- title:
--   Upper Theory: theta unramified of kills roots of unity
-- statement:
--   The Upper Theory construction uses the theta unramified of kills roots of unity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ThetaUnramifiedOfKillsRootsOfUnity.lean#L60-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/ThetaUnramifiedOfKillsRootsOfUnity.lean#L60-L79

import Definitions.hex_c8.hex_7e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_AdjointLowWeight_SymmetricCubeSymplecticSimilitude
import Definitions.hex_c0.hex_f4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_ThetaUnramifiedOfKillsRootsOfUnity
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

theorem UpperTheory.theta_unramified_of_kills_roots_of_unity :
    UpperTheory.V.Sd.S3.ThetaUnr := by sorry
