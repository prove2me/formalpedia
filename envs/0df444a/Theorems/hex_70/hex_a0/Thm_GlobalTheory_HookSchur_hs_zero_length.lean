-- Prove2me | Theorems.hex_70.hex_a0.Thm_GlobalTheory_HookSchur_hs_zero_length
-- name    : GlobalTheory.HookSchur.hs_zero_length
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:21:25.971103+00:00
-- url     : https://prove2.me/theorems/70a0d4e2-27f2-4a52-aecb-372289a3de1d
-- title:
--   Hook Schur: hs zero length
-- statement:
--   The Hook Schur construction uses the hs zero length property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookDeterminantRatio.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HookDeterminantRatio.lean#L20-L21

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

theorem GlobalTheory.HookSchur.hs_zero_length (N r : ℕ) : hs x N 0 r = if r = 0 then 1 else 0 := by sorry
