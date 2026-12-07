-- Prove2me | Theorems.hex_85.hex_fa.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_mkQ
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.mkQ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:43.233479+00:00
-- url     : https://prove2.me/theorems/85fac2ba-b8d6-563b-b06b-5449adef72d5
-- title:
--   Unramified From Splitting Criterion: mk Q
-- statement:
--   The Unramified From Splitting Criterion construction uses the mk Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/ConjOfSqNonneg.lean#L45-L92
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/ConjOfSqNonneg.lean#L45-L92

import Mathlib
import Definitions.hex_0d.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertSplitAlt
import Definitions.hex_11.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmSubfieldsCompositumClosed
import Definitions.hex_fa.hex_99.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ConjOfSqNonneg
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
open Polynomial
open scoped IntermediateField

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.mkQ :
    MkQ := by sorry
