-- Prove2me | Theorems.hex_b7.hex_c3.Thm_GlobalTheory_OneFunctional_RowWeights_nR_mono
-- name    : GlobalTheory.OneFunctional.RowWeights.nR_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:06:58.256443+00:00
-- url     : https://prove2.me/theorems/b7c36ec3-b7e1-5b90-b837-f3a6a727bb63
-- title:
--   Row Weights: n R mono
-- statement:
--   The Row Weights construction uses the n R mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGanGrossPrasadRowWeights.lean#L165-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsGanGrossPrasadRowWeights.lean#L165-L168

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

theorem GlobalTheory.OneFunctional.RowWeights.nR_mono {i j : ℕ} (h : i ≤ j) : S.nR i ≤ S.nR j := by sorry
