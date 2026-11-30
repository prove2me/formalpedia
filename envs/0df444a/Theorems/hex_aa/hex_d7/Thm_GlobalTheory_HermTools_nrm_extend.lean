-- Prove2me | Theorems.hex_aa.hex_d7.Thm_GlobalTheory_HermTools_nrm_extend
-- name    : GlobalTheory.HermTools.nrm_extend
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:00:36.987987+00:00
-- url     : https://prove2.me/theorems/aad719d7-532e-5efb-bf3e-f11c673d3590
-- title:
--   Herm Tools: nrm extend
-- statement:
--   The Herm Tools construction uses the nrm extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LinearIndependentBasisCoords.lean#L197-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LinearIndependentBasisCoords.lean#L197-L198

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

theorem GlobalTheory.HermTools.nrm_extend (h : HermFam K V) (τ : E →+* ℂ) (x : V) : (extend hι h).nrm τ (ι x) = h.nrm (τ.comp j) x := by sorry
