-- Prove2me | Theorems.hex_84.hex_bf.Thm_UpperTheory_Reformulated_B_FreeAtCompGaloisEmbedding_aux1
-- name    : UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.aux1
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T09:38:44.395955+00:00
-- url     : https://prove2.me/theorems/84bf9e6a-e048-5da2-a400-cd5e9d1696f4
-- title:
--   Free At Comp Galois Embedding: aux1
-- statement:
--   The Free At Comp Galois Embedding construction uses the aux1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FreeRatios.lean#L3-L6
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CapelliIdentities/FreeRatios.lean#L3-L6

import Mathlib
import Definitions.hex_d6.hex_a8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_FreeRatios
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

theorem UpperTheory.Reformulated.B.FreeAtCompGaloisEmbedding.aux1 :
    ∀ (Ω : Type) [inst : Field Ω] [inst_1 : CharZero Ω], Module.IsTorsionFree ℚ Ω := by sorry
