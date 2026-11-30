-- Prove2me | Theorems.hex_5c.hex_2e.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_pair_sum
-- name    : GlobalTheory.CompanionTheory.CoefId.Unique.pair_sum
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T17:45:36.513132+00:00
-- url     : https://prove2.me/theorems/5c2e8ace-af1e-5eb5-bc5d-9d85adb63bd2
-- title:
--   Unique: pair sum
-- statement:
--   The Unique construction uses the pair sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L20-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ScoreRigidityPermEqOne.lean#L20-L32

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.CoefId.Unique.pair_sum (v : Fin n → ℤ) (T : Finset (Fin n × Fin n)) (hT : T ⊆ prs n) :
    ∑ a, v a * score T a = ∑ p ∈ prs n, (if p ∈ T then v p.1 else v p.2) := by sorry
