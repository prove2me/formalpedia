-- Prove2me | Theorems.hex_75.hex_c6.Thm_GlobalTheory_T_character_trivial_of_nonzero_sum
-- name    : GlobalTheory.T.character_trivial_of_nonzero_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:12:18.521247+00:00
-- url     : https://prove2.me/theorems/75c6496a-056c-5673-82a2-7a763f3bdcfc
-- title:
--   T: character trivial of nonzero sum
-- statement:
--   The T construction uses the character trivial of nonzero sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterTrivialOfNonzeroSumStatement.lean#L16-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterTrivialOfNonzeroSumStatement.lean#L16-L19

import Mathlib
import Definitions.hex_0b.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTrivialOfNonzeroSum
import Mathlib
import Definitions.hex_65.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsReps
import Definitions.hex_fa.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterTrivialOfNonzeroSumStatement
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.character_trivial_of_nonzero_sum : ∀ {A : Type} [AddCommGroup A] (T large₂ : AddSubgroup A) (R : Finset A) (χ : A → ℂ),
  (∀ a ∈ T, ∀ b ∈ T, χ (a + b) = χ a * χ b) → (∀ l ∈ large₂, l ∈ T ∧ χ l = 1) → (∀ r ∈ R, r ∈ T) →
  (∀ m ∈ T, ∃! r, r ∈ R ∧ ∃ l ∈ large₂, m = r + l) → (∑ r ∈ R, χ r) ≠ 0 → ∀ m ∈ T, χ m = 1 := by sorry
