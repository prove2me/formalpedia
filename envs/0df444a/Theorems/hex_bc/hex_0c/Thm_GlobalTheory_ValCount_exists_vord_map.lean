-- Prove2me | Theorems.hex_bc.hex_0c.Thm_GlobalTheory_ValCount_exists_vord_map
-- name    : GlobalTheory.ValCount.exists_vord_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:43:36.346916+00:00
-- url     : https://prove2.me/theorems/bc0ceec2-df3c-4bd2-9dfc-a80d352bc3b7
-- title:
--   Val Count: exists vord map
-- statement:
--   The Val Count construction uses the exists vord map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L120-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/LocalEmbeddings/ValCount.lean#L120-L138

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

theorem GlobalTheory.ValCount.exists_vord_map (φ : K →+* L) (V : ValuationSubring L) [IsDiscreteValuationRing V]
    [IsDiscreteValuationRing (V.comap φ)] :
    ∃ e : ℤ, 0 < e ∧ ∀ a : K, a ≠ 0 → vord V (φ a) = e * vord (V.comap φ) a := by sorry
