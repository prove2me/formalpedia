-- Prove2me | Theorems.hex_b3.hex_28.Thm_UpperTheory_Gal_UnramifiedFromSplittingCriterion_Good_inf
-- name    : UpperTheory.Gal.UnramifiedFromSplittingCriterion.Good.inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T20:48:34.615257+00:00
-- url     : https://prove2.me/theorems/b32812c8-d0ee-5342-aca9-63aaeb40b9da
-- title:
--   Good: inf
-- statement:
--   The Good construction uses the inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/NumberField.lean#L34-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/InertiaQuadraticRamification/NumberField.lean#L34-L36

import Mathlib
import Definitions.hex_85.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_RegPolOfRepOf
import Definitions.hex_9c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CyclicBaseChangeC
import Definitions.hex_d0.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_InertiaQuadraticRamification_NumberField
import Theorems.hex_a9.hex_b5.Thm_GlobalTheory_AutomorphicL2Unitary_IsSubrep_inf
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_35.hex_89.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_inf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.HeckeGal GlobalTheory.CuspRep UpperTheory.V.Published
open UpperTheory UpperTheory.Gal UpperTheory.Gal.UnramifiedFromSplittingCriterion

theorem UpperTheory.Gal.UnramifiedFromSplittingCriterion.Good.inf {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] {H H' : Subgroup (G F Ω)} (h : Good H) (h' : Good H') :
    Good (H ⊓ H') := by sorry
