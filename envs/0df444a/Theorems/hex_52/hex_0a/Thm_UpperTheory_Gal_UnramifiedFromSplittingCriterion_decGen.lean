-- Prove2me | Theorems.hex_52.hex_0a.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_decGen
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.decGen
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:09.627047+00:00
-- url     : https://prove2.me/theorems/520a2b26-97f4-516a-9d13-08c0889ee8a9
-- title:
--   Unramified From Splitting Criterion: dec Gen
-- statement:
--   The Unramified From Splitting Criterion construction uses the dec Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/DecGen.lean#L50-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/DecGen.lean#L50-L121

import Mathlib
import Definitions.hex_0d.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_InertSplitAlt
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_32.hex_f7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_DecGen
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

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.decGen :
    DecGen := by sorry
