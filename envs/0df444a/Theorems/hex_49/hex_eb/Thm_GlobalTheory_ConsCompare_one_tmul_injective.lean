-- Prove2me | Theorems.hex_49.hex_eb.Thm_GlobalTheory_ConsCompare_one_tmul_injective
-- name    : GlobalTheory.ConsCompare.one_tmul_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T22:34:14.081311+00:00
-- url     : https://prove2.me/theorems/49eb5086-fcc5-5577-aaf8-1def69e2528f
-- title:
--   Cons Compare: one tmul injective
-- statement:
--   The Cons Compare construction uses the one tmul injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L201-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AutCongrContinuousCycInertia.lean#L201-L208

import Mathlib
import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_df.hex_b1.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_CharPolyRootsConstruction
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_ca.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AutCongrContinuousCycInertia
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ConsCompare

theorem GlobalTheory.ConsCompare.one_tmul_injective (O B M : Type) [CommRing O] [CommRing B] [Algebra O B] [AddCommGroup M]
    [Module O M] [Module.Flat O M] (h : Function.Injective (algebraMap O B)) :
    Function.Injective (TensorProduct.mk O B M 1) := by sorry
