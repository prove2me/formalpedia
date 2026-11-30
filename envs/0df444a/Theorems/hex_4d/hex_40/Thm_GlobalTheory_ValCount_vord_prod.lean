-- Prove2me | Theorems.hex_4d.hex_40.Thm_GlobalTheory_ValCount_vord_prod
-- name    : GlobalTheory.ValCount.vord_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:43:38.905355+00:00
-- url     : https://prove2.me/theorems/4d40d58e-3e36-445f-85e9-2ac167c900d3
-- title:
--   Val Count: vord prod
-- statement:
--   The Val Count construction uses the vord prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L67-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L67-L75

import Mathlib
import Definitions.hex_93.hex_da.Def_Development_AutomorphicArithmetic_LocalEmbeddings_ValCount
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open IsLocalRing
open GlobalTheory GlobalTheory.ValCount
variable {K L : Type} [Field K] [Field L]

theorem GlobalTheory.ValCount.vord_prod (V : ValuationSubring L) {ι : Type} (s : Finset ι) (x : ι → L) (hx : ∀ i ∈ s, x i ≠ 0) :
    vord V (∏ i ∈ s, x i) = ∑ i ∈ s, vord V (x i) := by sorry
