-- Prove2me | Theorems.hex_cb.hex_c8.Thm_GlobalTheory_FiniteAmple_coeff_revChar_mul
-- name    : GlobalTheory.FiniteAmple.coeff_revChar_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T23:15:56.732575+00:00
-- url     : https://prove2.me/theorems/cbc8b3cb-14e6-52d0-b099-597d106f32c2
-- title:
--   Finite Ample: coeff rev Char mul
-- statement:
--   The Finite Ample construction uses the coeff rev Char mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSecImageNonzeroLocus.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSecImageNonzeroLocus.lean#L27-L44

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_a5.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSecImageNonzeroLocus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FiniteAmple
open Polynomial CategoryTheory
variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']

theorem GlobalTheory.FiniteAmple.coeff_revChar_mul (φ : A →+* B) (h : FinFree φ) (u : A) (b : B) (k : ℕ) :
    (revChar φ h (φ u * b)).coeff k = u ^ k * (revChar φ h b).coeff k := by sorry
