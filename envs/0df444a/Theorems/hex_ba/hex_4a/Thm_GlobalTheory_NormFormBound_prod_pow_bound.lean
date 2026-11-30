-- Prove2me | Theorems.hex_ba.hex_4a.Thm_GlobalTheory_NormFormBound_prod_pow_bound
-- name    : GlobalTheory.NormFormBound.prod_pow_bound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T11:40:16.175809+00:00
-- url     : https://prove2.me/theorems/ba4a4b66-871a-4be2-992e-7c765df288ef
-- title:
--   Norm Form Bound: prod pow bound
-- statement:
--   The Norm Form Bound construction uses the prod pow bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormForm.lean#L7-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsNormForm.lean#L7-L20

import Mathlib
import Definitions.hex_a7.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory GlobalTheory.NormFormBound

theorem GlobalTheory.NormFormBound.prod_pow_bound {k σ : Type} [Field k] (s : Finset σ) (m : σ → ℕ) (p : σ → k[X]) (d : ℕ)
    (hp : ∀ i, (p i).natDegree ≤ d) :
    (∏ i ∈ s, p i ^ m i).natDegree ≤ (∑ i ∈ s, m i) * d ∧
      (∏ i ∈ s, p i ^ m i).coeff ((∑ i ∈ s, m i) * d) = ∏ i ∈ s, (p i).coeff d ^ m i := by sorry
