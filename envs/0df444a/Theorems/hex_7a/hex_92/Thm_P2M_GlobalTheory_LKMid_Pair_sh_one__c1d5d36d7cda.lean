-- Prove2me | Theorems.hex_7a.hex_92.Thm_P2M_GlobalTheory_LKMid_Pair_sh_one__c1d5d36d7cda
-- name    : P2M_GlobalTheory_LKMid_Pair_sh_one__c1d5d36d7cda
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:04.537295+00:00
-- url     : https://prove2.me/theorems/7a92d663-36fe-5b91-b8e7-b8b114e68eda
-- title:
--   P2 M Global Theory LKMid Pair sh one  c1d5d36d7cda: P2 M Global Theory LKMid Pair sh one  c1d5d36d7cda
-- statement:
--   The P2 M Global Theory LKMid Pair sh one  c1d5d36d7cda construction uses the P2 M Global Theory LKMid Pair sh one  c1d5d36d7cda property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPairScalarIsomorphicEquivalence.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPairScalarIsomorphicEquivalence.lean#L13-L14

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_b7.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairScalarIsomorphicEquivalence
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
open GlobalTheory GlobalTheory.LKMid GlobalTheory.LKMid.Pair
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}

theorem P2M_GlobalTheory_LKMid_Pair_sh_one__c1d5d36d7cda : sh G (1 : G.C) = 1 := by sorry

alias «GlobalTheory».«LKMid».«Pair».«sh_one'» := P2M_GlobalTheory_LKMid_Pair_sh_one__c1d5d36d7cda
