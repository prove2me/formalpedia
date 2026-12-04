-- Prove2me | Theorems.hex_94.hex_5c.Thm_GlobalTheory_HCChar_finite_comm_diagonal
-- name    : GlobalTheory.HCChar.finite_comm_diagonal
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:06:58.945823+00:00
-- url     : https://prove2.me/theorems/945cd1b2-402e-5003-a012-b64e16ba777d
-- title:
--   HCChar: finite comm diagonal
-- statement:
--   The HCChar construction uses the finite comm diagonal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeylGroupOrderNeZero.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeylGroupOrderNeZero.lean#L9-L27

import Mathlib
import Definitions.hex_a2.hex_70.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesCharacter
import Definitions.hex_ca.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeylGroupOrderNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial GlobalTheory.Orb GlobalTheory.HCChar
open Formalism.REAL (UJ)
open GlobalTheory GlobalTheory.HCChar

theorem GlobalTheory.HCChar.finite_comm_diagonal {n : ℕ} {z : Fin n → ℂ} (hz : Function.Injective z) :
    {M : Matrix (Fin n) (Fin n) ℂ | M * diagonal z = diagonal z * M ∧ M.charpoly = (diagonal z).charpoly}.Finite := by sorry
