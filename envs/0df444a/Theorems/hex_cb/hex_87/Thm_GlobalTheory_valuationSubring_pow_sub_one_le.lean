-- Prove2me | Theorems.hex_cb.hex_87.Thm_GlobalTheory_valuationSubring_pow_sub_one_le
-- name    : GlobalTheory.valuationSubring_pow_sub_one_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T12:43:16.349903+00:00
-- url     : https://prove2.me/theorems/cb87009e-958d-4652-b52a-4f8a94ed21d3
-- title:
--   Global Theory: valuation Subring pow sub one le
-- statement:
--   The Global Theory construction uses the valuation Subring pow sub one le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationZetaSubOnePowTotient.lean#L7-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ValuationZetaSubOnePowTotient.lean#L7-L16

import Mathlib
import Definitions.hex_8d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationZetaSubOnePowTotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open Polynomial

theorem GlobalTheory.valuationSubring_pow_sub_one_le {Ω : Type} [Field Ω] (A : ValuationSubring Ω) {x : Ω}
    (hx : A.valuation x ≤ 1) (k : ℕ) :
    A.valuation (x ^ k - 1) ≤ A.valuation (x - 1) := by sorry
