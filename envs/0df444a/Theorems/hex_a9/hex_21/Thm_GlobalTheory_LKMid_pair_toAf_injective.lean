-- Prove2me | Theorems.hex_a9.hex_21.Thm_GlobalTheory_LKMid_pair_toAf_injective
-- name    : GlobalTheory.LKMid.pair_toAf_injective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T18:48:04.874839+00:00
-- url     : https://prove2.me/theorems/a921565f-cc6f-5658-8b56-414b2a887e46
-- title:
--   LKMid: pair to Af injective
-- statement:
--   The LKMid construction uses the pair to Af injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudePairAdelicProdUnramifiedEmbeddingInjec.lean#L23-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudePairAdelicProdUnramifiedEmbeddingInjec.lean#L23-L42

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_c4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairAdelicProdUnramifiedEmbeddingInjec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid

theorem GlobalTheory.LKMid.pair_toAf_injective {p : ℕ} [Fact p.Prime] {G : HTGroup p} (P : Pair G) (x : (AfP p ⊗[ℚ] G.C)ˣ)
    (t : (AfP p)ˣ) (hx : Triv G (AfP p) P.β x t) : Function.Injective (P.toAf x t hx) := by sorry
