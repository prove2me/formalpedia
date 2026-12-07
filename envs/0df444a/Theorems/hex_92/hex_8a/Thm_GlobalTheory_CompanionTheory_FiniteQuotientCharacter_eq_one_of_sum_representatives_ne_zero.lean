-- Prove2me | Theorems.hex_92.hex_8a.Thm_GlobalTheory_CompanionTheory_FiniteQuotientCharacter_eq_one_of_sum_representatives_ne_zero
-- name    : GlobalTheory.CompanionTheory.FiniteQuotientCharacter.eq_one_of_sum_representatives_ne_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:59:15.280518+00:00
-- url     : https://prove2.me/theorems/928a2294-46af-5170-94e7-0ea524363023
-- title:
--   Finite Quotient Character: eq one of sum representatives ne zero
-- statement:
--   The Finite Quotient Character construction uses the eq one of sum representatives ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterTrivialOfNonzeroSum.lean#L15-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterTrivialOfNonzeroSum.lean#L15-L54

import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_0b.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTrivialOfNonzeroSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
open GroundTheory.Global.AdicLiesOver
open GlobalTheory.CompanionTheory.FexTheta
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FiniteQuotientCharacter

theorem GlobalTheory.CompanionTheory.FiniteQuotientCharacter.eq_one_of_sum_representatives_ne_zero {A : Type} [AddCommGroup A] (T large₂ : AddSubgroup A)
    (R : Finset A) (χ : A → ℂ)
    (hχ : ∀ a ∈ T, ∀ b ∈ T, χ (a + b) = χ a * χ b) (hL : ∀ l ∈ large₂, l ∈ T ∧ χ l = 1)
    (hR : ∀ r ∈ R, r ∈ T) (hU : ∀ m ∈ T, ∃! r, r ∈ R ∧ ∃ l ∈ large₂, m = r + l)
    (hS : (∑ r ∈ R, χ r) ≠ 0) : ∀ m ∈ T, χ m = 1 := by sorry
