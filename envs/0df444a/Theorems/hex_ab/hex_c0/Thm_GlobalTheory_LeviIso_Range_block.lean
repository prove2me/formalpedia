-- Prove2me | Theorems.hex_ab.hex_c0.Thm_GlobalTheory_LeviIso_Range_block
-- name    : GlobalTheory.LeviIso.Range.block
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:31:57.154639+00:00
-- url     : https://prove2.me/theorems/abc0a9a6-1031-5b5d-a358-aaf7f8ecca4d
-- title:
--   Range: block
-- statement:
--   The Range construction uses the block property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemIsotropicFlagSelfAdjointLeviIffBlock.lean#L96-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/MemIsotropicFlagSelfAdjointLeviIffBlock.lean#L96-L183

import Mathlib
import Definitions.hex_02.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SigmaFiniteOfRealSmul
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemIsotropicFlagSelfAdjointLeviIffBlock
import Theorems.hex_6b.hex_8c.Thm_Formalism_REAL_Jm_conjTranspose
import Theorems.hex_aa.hex_83.Thm_Formalism_REAL_Jm_mul_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase GlobalTheory.LeviIso
open Formalism.REAL (Jm UJ inUJ Jm_mul_self Jm_conjTranspose)
open GlobalTheory GlobalTheory.LeviIso GlobalTheory.LeviIso.Range
variable {n n₀ a : ℕ} {j : Fin a → ℕ} {ε : Fin n → Bool} {ε₀ : Fin n₀ → Bool}
  {B : ∀ i, Matrix (Fin n) (Fin (j i)) ℂ} {B₀ : Matrix (Fin n) (Fin n₀) ℂ}
  {W : Fin (a + 1) → Submodule ℂ (Fin n → ℂ)}

theorem GlobalTheory.LeviIso.Range.block (h : IsFrame ε ε₀ B B₀) {M : Matrix (Fin n) (Fin n) ℂ} (hU : Mᴴ * Jm ε * M = Jm ε)
    {x : ∀ i, Matrix (Fin (j i)) (Fin (j i)) ℂ} (h1 : ∀ i, M * B i = B i * x i)
    (h2 : ∀ i, Mᴴ * B i = B i * (x i)ᴴ) :
    (∀ i, (x i).det ≠ 0) ∧ inUJ ε₀ (B₀ᴴ * M * B₀) ∧ M = lev ε B B₀ x (B₀ᴴ * M * B₀) := by sorry
