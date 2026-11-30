-- Prove2me | Theorems.hex_b7.hex_d3.Thm_GlobalTheory_ValCount_vord_mul
-- name    : GlobalTheory.ValCount.vord_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:27:04.800372+00:00
-- url     : https://prove2.me/theorems/b7d3dcab-758b-42fd-af0d-e9b1548d55de
-- title:
--   Val Count: vord mul
-- statement:
--   The Val Count construction uses the vord mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L47-L52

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

theorem GlobalTheory.ValCount.vord_mul (V : ValuationSubring L) {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    vord V (x * y) = vord V x + vord V y := by sorry
