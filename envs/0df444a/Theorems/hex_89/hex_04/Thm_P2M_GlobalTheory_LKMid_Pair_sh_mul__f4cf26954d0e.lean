-- Prove2me | Theorems.hex_89.hex_04.Thm_P2M_GlobalTheory_LKMid_Pair_sh_mul__f4cf26954d0e
-- name    : P2M_GlobalTheory_LKMid_Pair_sh_mul__f4cf26954d0e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T18:47:18.497669+00:00
-- url     : https://prove2.me/theorems/890427e5-c0c6-548f-8906-3cc3a0005ff8
-- title:
--   P2 M Global Theory LKMid Pair sh mul  f4cf26954d0e: P2 M Global Theory LKMid Pair sh mul  f4cf26954d0e
-- statement:
--   The P2 M Global Theory LKMid Pair sh mul  f4cf26954d0e construction uses the P2 M Global Theory LKMid Pair sh mul  f4cf26954d0e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPairScalarIsomorphicEquivalence.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KottwitzPairScalarIsomorphicEquivalence.lean#L10-L11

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

theorem P2M_GlobalTheory_LKMid_Pair_sh_mul__f4cf26954d0e (a b : G.C) : sh G (a * b) = sh G b * sh G a := by sorry

alias «GlobalTheory».«LKMid».«Pair».«sh_mul'» := P2M_GlobalTheory_LKMid_Pair_sh_mul__f4cf26954d0e
