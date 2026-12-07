-- Prove2me | Theorems.hex_a3.hex_73.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_apartUp
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.apartUp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:34:44.936378+00:00
-- url     : https://prove2.me/theorems/a37391ed-3ff1-5815-b210-00e89bd7b463
-- title:
--   Unramified From Splitting Criterion: apart Up
-- statement:
--   The Unramified From Splitting Criterion construction uses the apart Up property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/ApartUp.lean#L21-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/ApartUp.lean#L21-L46

import Mathlib
import Definitions.hex_ff.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ThreeApartOf
import Definitions.hex_6c.hex_6e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_ApartUp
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

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.apartUp :
    ApartUp := by sorry
