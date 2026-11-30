-- Prove2me | Theorems.hex_b0.hex_87.Thm_P2M_GlobalTheory_LKCx_pairOf___19c3e64495af
-- name    : P2M_GlobalTheory_LKCx_pairOf___19c3e64495af
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:07:00.680313+00:00
-- url     : https://prove2.me/theorems/b08743c5-fe32-5a1c-918a-93e61f405396
-- title:
--   P2 M Global Theory LKCx pair Of   19c3e64495af: P2 M Global Theory LKCx pair Of   19c3e64495af
-- statement:
--   The P2 M Global Theory LKCx pair Of   19c3e64495af construction uses the P2 M Global Theory LKCx pair Of   19c3e64495af property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairOfC.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairOfC.lean#L22-L23

import Mathlib
import Definitions.hex_5b.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinpolyIrreducibleNatDegreeOfRankOne
import Definitions.hex_8d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairOfC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKCx
variable {p : ℕ} [Fact p.Prime]

theorem P2M_GlobalTheory_LKCx_pairOf___19c3e64495af {G : HTGroup p} (F : Form G) (r : grp G F.β) (h : RegEl G (r : G.Cˣ × ℚˣ).1) :
    (pairOf F r h).β = F.β := by sorry

alias «GlobalTheory».«LKCx».«pairOf_β» := P2M_GlobalTheory_LKCx_pairOf___19c3e64495af
