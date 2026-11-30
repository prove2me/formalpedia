-- Prove2me | Theorems.hex_95.hex_32.Thm_GlobalTheory_PrismHodge_isDomain_ainf
-- name    : GlobalTheory.PrismHodge.isDomain_ainf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:24:00.116249+00:00
-- url     : https://prove2.me/theorems/95321eb4-c27c-563f-9e65-269b010ca2fa
-- title:
--   Prism Hodge: is Domain ainf
-- statement:
--   The Prism Hodge construction uses the is Domain ainf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeAtOfPrismaticDieudonneAt.lean#L39-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HodgeAtOfPrismaticDieudonneAt.lean#L39-L42

import Mathlib
import Definitions.hex_b0.hex_98.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonneAt_6d5b8d090c035a09
import Definitions.hex_a9.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeAtOfPrismaticDieudonneAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory WittVector Ideal TensorProduct Coalgebra
open GlobalTheory GlobalTheory.PrismHodge
open GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published
variable {p : ℕ} [Fact p.Prime] {C : Type} [NormedField C] [NormedAlgebra ℚ_[p] C]
  {O : Type} [CommRing O] [Algebra O C] (H : IsIntegers O C)
include H
variable [Fact ¬IsUnit (p : O)] [IsAdicComplete (span {(p : O)}) O]
omit [IsAdicComplete (span {(p : O)}) O]

theorem GlobalTheory.PrismHodge.isDomain_ainf : IsDomain (Ainf p O) := by sorry
