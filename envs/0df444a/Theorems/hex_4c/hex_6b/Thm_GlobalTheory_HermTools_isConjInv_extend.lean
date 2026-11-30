-- Prove2me | Theorems.hex_4c.hex_6b.Thm_GlobalTheory_HermTools_isConjInv_extend
-- name    : GlobalTheory.HermTools.isConjInv_extend
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:00:46.013261+00:00
-- url     : https://prove2.me/theorems/4c6b2983-351d-5e0b-9bad-132d03ab60eb
-- title:
--   Herm Tools: is Conj Inv extend
-- statement:
--   The Herm Tools construction uses the is Conj Inv extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LinearIndependentBasisCoords.lean#L200-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LinearIndependentBasisCoords.lean#L200-L201

import Mathlib
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_b3.hex_23.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LinearIndependentBasisCoords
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
open GlobalTheory GlobalTheory.HermTools
open ReciprocityTheory.GeometryOfNumbersTheory Matrix NumberField
open scoped ComplexOrder ComplexConjugate
variable {K E : Type*} [Field K] [Field E] {V V' : Type*} [AddCommGroup V] [Module K V]
variable [AddCommGroup V'] [Module E V'] {j : K →+* E}
variable {ι : V →ₛₗ[j] V'} (hι : IsExtension ι)
variable [FiniteDimensional K V]

theorem GlobalTheory.HermTools.isConjInv_extend {h : HermFam K V} (hh : h.IsConjInv) : (extend hι h).IsConjInv := by sorry
