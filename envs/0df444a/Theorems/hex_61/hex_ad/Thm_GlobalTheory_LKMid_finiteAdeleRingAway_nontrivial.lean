-- Prove2me | Theorems.hex_61.hex_ad.Thm_GlobalTheory_LKMid_finiteAdeleRingAway_nontrivial
-- name    : GlobalTheory.LKMid.finiteAdeleRingAway_nontrivial
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:03:29.879456+00:00
-- url     : https://prove2.me/theorems/61ade186-fae5-46b6-b56f-497fca1adab3
-- title:
--   LKMid: finite Adele Ring Away nontrivial
-- statement:
--   The LKMid construction uses the finite Adele Ring Away nontrivial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudePairAdelicProdUnramifiedEmbeddingInjec.lean#L8-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SimilitudePairAdelicProdUnramifiedEmbeddingInjec.lean#L8-L21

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

theorem GlobalTheory.LKMid.finiteAdeleRingAway_nontrivial (p : ℕ) [Fact p.Prime] : Nontrivial (AfP p) := by sorry
