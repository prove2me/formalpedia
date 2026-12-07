-- Prove2me | Theorems.hex_89.hex_12.Thm_GlobalTheory_T_pDivisibleGroup_lattice_free_rank_height
-- name    : GlobalTheory.T.pDivisibleGroup_lattice_free_rank_height
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:29:47.800546+00:00
-- url     : https://prove2.me/theorems/89122ac8-fbec-5db9-84f3-1bba6388dd2f
-- title:
--   T: p Divisible Group lattice free rank height
-- statement:
--   The T construction uses the p Divisible Group lattice free rank height property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupLatticeFreeRankHeightStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivisibleGroupLatticeFreeRankHeightStatement.lean#L6-L7

import Mathlib
import Definitions.hex_1c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupLatticeFreeRankHeight
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupLatticeFreeRankHeightStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.pDivisibleGroup_lattice_free_rank_height : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ G : PDivGroup p O, HasDatum hε G → Module.Free (Ainf p O) (latt G) ∧ Module.Finite (Ainf p O) (latt G) ∧ Module.finrank (Ainf p O) (latt G) = G.height := by sorry
