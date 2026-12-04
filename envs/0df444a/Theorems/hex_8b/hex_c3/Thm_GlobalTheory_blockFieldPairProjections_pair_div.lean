-- Prove2me | Theorems.hex_8b.hex_c3.Thm_GlobalTheory_blockFieldPairProjections_pair_div
-- name    : GlobalTheory.blockFieldPairProjections.pair_div
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:55:24.959487+00:00
-- url     : https://prove2.me/theorems/8bc30b6a-cf43-54a2-8f03-ca39fc7f023c
-- title:
--   block Field Pair Projections: pair div
-- statement:
--   The block Field Pair Projections construction uses the pair div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponent.lean#L242-L251
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLocalComponent.lean#L242-L251

import Mathlib
import Definitions.hex_30.hex_10.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ThetaMod
import Definitions.hex_cb.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.blockFieldPairProjections
open NumberField IsDedekindDomain ReciprocityTheory.Aut TensorProduct
variable {L : Type} [Field L] [NumberField L] [IsCMField L]
local notation3 "L⁺" => maximalRealSubfield L

theorem GlobalTheory.blockFieldPairProjections.pair_div (s : SplitPlace L) (δ : 𝓞 L) {N : ℕ} (hN : 0 < N) {a b : s.v.adicCompletion L⁺}
    (h1 : (a + b) / 2 / N ∈ s.v.adicCompletionIntegers L⁺)
    (h2 : (a - b) / (2 * s.i δ) / N ∈ s.v.adicCompletionIntegers L⁺) :
    ∃ y ∈ ALint L, pair s δ a b = (N : AL L) * y := by sorry
