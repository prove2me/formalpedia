-- Prove2me | Theorems.hex_86.hex_ce.Thm_GlobalTheory_classGroup_mk0_mul_mul_pow_eq_one_of_span_eq
-- name    : GlobalTheory.classGroup_mk0_mul_mul_pow_eq_one_of_span_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:11:56.657823+00:00
-- url     : https://prove2.me/theorems/86ce9843-c30c-5e4f-bdf9-9bdced40d0a0
-- title:
--   Global Theory: class Group mk0 mul mul pow eq one of span eq
-- statement:
--   The Global Theory construction uses the class Group mk0 mul mul pow eq one of span eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FunctionFieldClassGroupPowers.lean#L11-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FunctionFieldClassGroupPowers.lean#L11-L22

import Mathlib
import Definitions.hex_9c.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DegreeCountMaximalIdealGeneratesProductStatement
import Definitions.hex_87.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFormalDeformationPowerSeriesSolutionStatement
import Definitions.hex_01.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsLinearSystemMaximalDegreeFactorizationStatement
import Definitions.hex_5b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SpecialiseGenericSolutionAlmostAllPointsStatement
import Definitions.hex_cd.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FunctionFieldClassGroupPowers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory

theorem GlobalTheory.classGroup_mk0_mul_mul_pow_eq_one_of_span_eq {A : Type} [CommRing A] [IsDedekindDomain A]
    (N : ℕ) (P D C : Ideal A) (f : A) (hP : P ∈ nonZeroDivisors (Ideal A))
    (hD : D ∈ nonZeroDivisors (Ideal A)) (hC : C ∈ nonZeroDivisors (Ideal A))
    (h : Ideal.span {f} = P * D * C ^ N) :
    ClassGroup.mk0 ⟨P, hP⟩ * ClassGroup.mk0 ⟨D, hD⟩ * ClassGroup.mk0 ⟨C, hC⟩ ^ N = 1 := by sorry
