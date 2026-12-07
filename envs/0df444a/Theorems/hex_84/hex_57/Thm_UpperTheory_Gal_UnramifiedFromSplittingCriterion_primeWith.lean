-- Prove2me | Theorems.hex_84.hex_57.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_primeWith
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.primeWith
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:57:24.42931+00:00
-- url     : https://prove2.me/theorems/84570f45-8dca-5cee-9876-d6019790c4aa
-- title:
--   Unramified From Splitting Criterion: prime With
-- statement:
--   The Unramified From Splitting Criterion construction uses the prime With property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/PrimeWith.lean#L109-L283
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/PrimeWith.lean#L109-L283

import Mathlib
import Definitions.hex_0d.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertSplitAlt
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_ec.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsOpenNormalFiniteIndexLeAbsGaloisGroup
import Definitions.hex_d3.hex_7b.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_PrimeWith
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published GlobalTheory.RealGal GlobalTheory.UnitaryBC
open UpperTheory.Gal.UnramifiedFromSplittingCriterion
open scoped Pointwise

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.primeWith :
    DecGen → PrimeWith := by sorry
