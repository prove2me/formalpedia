-- Prove2me | Theorems.hex_8a.hex_d4.Thm_ExactPatternStream_ImplementationProof_first_adaptive_promotion_header
-- name    : ExactPatternStream.ImplementationProof.first_adaptive_promotion_header
-- status  : Proved
-- author  : @cecece
-- created : 2026-12-02T21:36:07.008021+00:00
-- url     : https://prove2.me/theorems/8ad431a6-b357-5528-88a2-e37d816fb7f2
-- title:
--   Machine header at the first adaptive promotion
-- statement:
--   At sufficiently large word width, the initial change away from the first pattern symbol starts the first adaptive promotion. The joint seed draw has uniform law and the sampled row, scan position and packed seed cursor agree almost surely with the corresponding level of the construction. On return the program retains the residual modulus, an empty count and residual value, the unit register and root index zero. For a pattern of length $m$, its recursion fuel and remaining clock are
--   $$
--   m+2 \quad\text{and}\quad m-1
--   $$
--   as machine words.
-- source:
--   Gawrychowski, Janczewski, Jin and Nelson, An Improved Streaming Algorithm for Exact Pattern Matching, STOC 2027 submission, §9, Lemma 9.2, p. 29 (PDF p. 30). Derived implementation lemma in Stage.FirstAdaptivePromotion, declaration first_adaptive_promotion_header.

import Definitions.hex_d5.hex_64.Def_ExactPatternStream_StreamingImplementation

open ExactPatternStream
open ExactPatternStream.ImplementationProof
open DynBrooks MachineProof OnlineReport SeedRow PackedRAM MeasureTheory

theorem ExactPatternStream.ImplementationProof.first_adaptive_promotion_header (k : ℕ) : FirstAdaptivePromotionLaw k FirstPromotionHeader := by sorry
