-- Prove2me | Theorems.hex_74.hex_68.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_degOf
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.degOf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:58:11.355869+00:00
-- url     : https://prove2.me/theorems/74680bfa-9953-5152-87f2-affdb67fa169
-- title:
--   Unramified From Splitting Criterion: deg Of
-- statement:
--   The Unramified From Splitting Criterion construction uses the deg Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/ValuationLeOneOfInteger.lean#L52-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/ValuationLeOneOfInteger.lean#L52-L135

import Mathlib
import Definitions.hex_b7.hex_96.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertiaGenAlt
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_90.hex_35.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ValuationLeOneOfInteger
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open scoped Pointwise
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.degOf : DegOf := by sorry
