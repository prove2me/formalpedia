-- Prove2me | Theorems.hex_6f.hex_39.Thm_GlobalTheory_exists_class_group_mk0_eq_mul_pow
-- name    : GlobalTheory.exists_class_group_mk0_eq_mul_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T13:12:02.872207+00:00
-- url     : https://prove2.me/theorems/6f399e20-e9a8-5ff1-816a-b3ea452a025c
-- title:
--   Global Theory: exists class group mk0 eq mul pow
-- statement:
--   The Global Theory construction uses the exists class group mk0 eq mul pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FunctionFieldClassGroupPowers.lean#L35-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/FunctionFieldClassGroupPowers.lean#L35-L74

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

theorem GlobalTheory.exists_class_group_mk0_eq_mul_pow :
    ∀ (k A : Type) [Field k] [IsAlgClosed k] [CharZero k] [CommRing A] [IsDedekindDomain A]
      [Algebra k A] [Algebra k[X] A] [IsScalarTower k k[X] A] [Module.Finite k[X] A]
      [Module.Free k[X] A] (N : ℕ), 2 ≤ N → ∀ P₀ : Ideal A, P₀.IsMaximal →
      ∀ h₀ : P₀ ∈ nonZeroDivisors (Ideal A), ∃ a : A, a ≠ 0 ∧ ∀ P : Ideal A, P.IsMaximal →
        a ∉ P → ∀ h : P ∈ nonZeroDivisors (Ideal A), ∃ d : ClassGroup A,
          ClassGroup.mk0 ⟨P, h⟩ = ClassGroup.mk0 ⟨P₀, h₀⟩ * d ^ N := by sorry
