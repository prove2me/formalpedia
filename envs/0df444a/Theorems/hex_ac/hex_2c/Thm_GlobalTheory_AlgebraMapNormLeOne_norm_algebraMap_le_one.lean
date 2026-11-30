-- Prove2me | Theorems.hex_ac.hex_2c.Thm_GlobalTheory_AlgebraMapNormLeOne_norm_algebraMap_le_one
-- name    : GlobalTheory.AlgebraMapNormLeOne.norm_algebraMap_le_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:21:02.348795+00:00
-- url     : https://prove2.me/theorems/ac2c3fd2-3f55-58d9-ba8a-bc57778e22b3
-- title:
--   Algebra Map Norm Le One: norm algebra Map le one
-- statement:
--   The Algebra Map Norm Le One construction uses the norm algebra Map le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAlgebraMapLeOneBis.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormAlgebraMapLeOneBis.lean#L7-L13

import Mathlib
import Definitions.hex_5c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapLeOneBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.AlgebraMapNormLeOne
open Polynomial

theorem GlobalTheory.AlgebraMapNormLeOne.norm_algebraMap_le_one (l : ℕ) [Fact (Nat.Prime l)] (a : ℤ_[l]) :
    ‖algebraMap ℤ_[l] (PadicAlgCl l) a‖ ≤ 1 := by sorry
