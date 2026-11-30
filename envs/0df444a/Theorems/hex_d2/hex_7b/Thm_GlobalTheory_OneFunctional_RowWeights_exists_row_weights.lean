-- Prove2me | Theorems.hex_d2.hex_7b.Thm_GlobalTheory_OneFunctional_RowWeights_exists_row_weights
-- name    : GlobalTheory.OneFunctional.RowWeights.exists_row_weights
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T01:06:45.797155+00:00
-- url     : https://prove2.me/theorems/d27b8780-d9d9-59eb-b899-b4f743993d0a
-- title:
--   Row Weights: exists row weights
-- statement:
--   The Row Weights construction uses the exists row weights property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGanGrossPrasadRowWeights.lean#L188-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGanGrossPrasadRowWeights.lean#L188-L230

import Mathlib
import Definitions.hex_89.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NonemptyInvFunEquiv
import Definitions.hex_39.hex_55.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsGanGrossPrasadRowWeights
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.IndefiniteRowSideFullHecke.MinorOrderedEntries GlobalTheory.OneFunctional Formalism.BasicNotions GlobalTheory.Branching
open scoped TensorProduct DirectSum
open GlobalTheory GlobalTheory.OneFunctional GlobalTheory.OneFunctional.RowWeights
variable {S : Sizes}

theorem GlobalTheory.OneFunctional.RowWeights.exists_row_weights (S : Sizes) (Q : Entries S) (hQ : Q.Good) :
    ∃ lam : ∀ j : Fin (S.m + 1), DomWeight (S.nR j), (∀ i, (lam 0).w i = hw Q.psiPar i) ∧
      (∀ i, (lam (Fin.last _)).w i = hw Q.bigPar i) ∧
      ∀ j : Fin S.m, StepW (Q.e j - (S.nR j.succ / 2 : ℕ)) (-Q.e j + (S.nR j.castSucc / 2 : ℕ))
        (lam j.castSucc) (lam j.succ) := by sorry
