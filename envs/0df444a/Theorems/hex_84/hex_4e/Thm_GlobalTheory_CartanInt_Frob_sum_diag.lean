-- Prove2me | Theorems.hex_84.hex_4e.Thm_GlobalTheory_CartanInt_Frob_sum_diag
-- name    : GlobalTheory.CartanInt.Frob.sum_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T01:48:25.46266+00:00
-- url     : https://prove2.me/theorems/844ec51b-9d2e-57b9-be94-3a24671977b5
-- title:
--   Frob: sum diag
-- statement:
--   The Frob construction uses the sum diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumNormEntriesLeSumSingularValues.lean#L17-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SumNormEntriesLeSumSingularValues.lean#L17-L28

import Mathlib
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_83.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SumNormEntriesLeSumSingularValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CartanInt GlobalTheory.CartanInt.Frob
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory

theorem GlobalTheory.CartanInt.Frob.sum_diag (p q : ℕ) (s : ℕ → ℝ) :
    ∑ a : Fin p, ∑ b : Fin q, (if (a : ℕ) = (b : ℕ) then s a else 0) =
      ∑ i ∈ Finset.range (min p q), s i := by sorry
