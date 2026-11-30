-- Prove2me | Theorems.hex_c3.hex_ce.Thm_GlobalTheory_FiniteAmple_mem_image_basicOpen_iff
-- name    : GlobalTheory.FiniteAmple.mem_image_basicOpen_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:25:34.28933+00:00
-- url     : https://prove2.me/theorems/c3cea8be-918c-5ba5-ba49-774c8e4a5afc
-- title:
--   Finite Ample: mem image basic Open iff
-- statement:
--   The Finite Ample construction uses the mem image basic Open iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSecImageNonzeroLocus.lean#L46-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/ExistsSecImageNonzeroLocus.lean#L46-L67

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

theorem GlobalTheory.FiniteAmple.mem_image_basicOpen_iff (φ : A →+* B) (h : FinFree φ) (b : B) (p : PrimeSpectrum A) :
    p ∈ PrimeSpectrum.comap φ '' PrimeSpectrum.basicOpen b ↔
      ∃ k, 1 ≤ k ∧ (revChar φ h b).coeff k ∉ p.asIdeal := by sorry
