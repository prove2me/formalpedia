-- Prove2me | Theorems.hex_c9.hex_41.Thm_GlobalTheory_AxSen_loss_mono
-- name    : GlobalTheory.AxSen.loss_mono
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-18T14:25:23.29029+00:00
-- url     : https://prove2.me/theorems/c941b6ab-d2a5-5a92-8b47-cb32f6240c9d
-- title:
--   Ax Sen: loss mono
-- statement:
--   The Ax Sen construction uses the loss mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFixedCongrAxLemmaOddPrime.lean#L86-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsFixedCongrAxLemmaOddPrime.lean#L86-L89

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

theorem GlobalTheory.AxSen.loss_mono {p n n' : ℕ} (hp : p.Prime) (h : n ≤ n') : loss p n ≤ loss p n' := by sorry
