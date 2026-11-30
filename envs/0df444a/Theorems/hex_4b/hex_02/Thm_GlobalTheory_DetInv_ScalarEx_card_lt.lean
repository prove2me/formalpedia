-- Prove2me | Theorems.hex_4b.hex_02.Thm_GlobalTheory_DetInv_ScalarEx_card_lt
-- name    : GlobalTheory.DetInv.ScalarEx.card_lt
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:30:50.103835+00:00
-- url     : https://prove2.me/theorems/4b023eda-b6e4-442b-aaf1-303dfe184f85
-- title:
--   Scalar Ex: card lt
-- statement:
--   The Scalar Ex construction uses the card lt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIotaScalarExactPair.lean#L71-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIotaScalarExactPair.lean#L71-L73

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_6d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIotaScalarExactPair
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.DetInv GlobalTheory.DetInv.ScalarEx

theorem GlobalTheory.DetInv.ScalarEx.card_lt {N a : ℕ} (h : a ≤ N) : Fintype.card {i : Fin N // (i : ℕ) < a} = a := by sorry
