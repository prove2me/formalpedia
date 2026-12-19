-- Prove2me | Theorems.hex_78.hex_6d.Thm_GlobalTheory_AxSen_loss_le_one
-- name    : GlobalTheory.AxSen.loss_le_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:21:46.168955+00:00
-- url     : https://prove2.me/theorems/786d5806-104a-5b74-81eb-332d531f5d4b
-- title:
--   Ax Sen: loss le one
-- statement:
--   The Ax Sen construction uses the loss le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFixedCongrAxLemmaOddPrime.lean#L95-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFixedCongrAxLemmaOddPrime.lean#L95-L102

import Mathlib
import Definitions.hex_92.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTLawAt
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_c6.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeNatCastIff
import Definitions.hex_d6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsChooseSmallPadicValAxInductionStatement
import Definitions.hex_fc.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedCongrAxLemmaOddPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.AxSen
variable {K : Type} [Field K] [Algebra ℚ K] {A : ValuationSubring K}

theorem GlobalTheory.AxSen.loss_le_one {p : ℕ} (hp : 3 ≤ p) (n : ℕ) : loss p n ≤ 1 := by sorry
