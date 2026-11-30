-- Prove2me | Theorems.hex_ae.hex_67.Thm_GlobalTheory_FieldSize_RayDegree_exists_mem_sub_one
-- name    : GlobalTheory.FieldSize.RayDegree.exists_mem_sub_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T13:34:33.240564+00:00
-- url     : https://prove2.me/theorems/ae67cc68-ce91-5274-a4e9-91f083d9c75a
-- title:
--   Ray Degree: exists mem sub one
-- statement:
--   The Ray Degree construction uses the exists mem sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HeckeIdealEqOfRay.lean#L21-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/HeckeIdealEqOfRay.lean#L21-L34

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_4b.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PowEqPowIffModEqOfIsPrimitiveRoot
import Definitions.hex_ad.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HeckeIdealEqOfRay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.FieldSize GlobalTheory.NT
open scoped IntermediateField nonZeroDivisors
open GlobalTheory GlobalTheory.FieldSize GlobalTheory.FieldSize.RayDegree
variable {R : Type} [CommRing R] [IsDedekindDomain R] {m : Ideal R}

theorem GlobalTheory.FieldSize.RayDegree.exists_mem_sub_one {I : Ideal R} (hI0 : I ≠ ⊥) (h : IsCoprime I m) : ∃ a ∈ I, a ≠ 0 ∧ a - 1 ∈ m := by sorry
