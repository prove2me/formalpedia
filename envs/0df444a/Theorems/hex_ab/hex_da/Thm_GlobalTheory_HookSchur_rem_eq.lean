-- Prove2me | Theorems.hex_ab.hex_da.Thm_GlobalTheory_HookSchur_rem_eq
-- name    : GlobalTheory.HookSchur.rem_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:37:15.142617+00:00
-- url     : https://prove2.me/theorems/abda8672-8e3a-40dc-a274-594320a79496
-- title:
--   Hook Schur: rem eq
-- statement:
--   The Hook Schur construction uses the rem eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookDeterminantRatio.lean#L65-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookDeterminantRatio.lean#L65-L81

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.HookSchur
variable {R : Type} [CommRing R] (x : ℕ → R)

theorem GlobalTheory.HookSchur.rem_eq (N : ℕ) : ∀ a i, i < N → rem x N a (x i) = x i ^ (N - 1 + a) := by sorry
