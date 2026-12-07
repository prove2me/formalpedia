-- Prove2me | Theorems.hex_bb.hex_36.Thm_GlobalTheory_GhostKer_mu_dvd_of_ghost
-- name    : GlobalTheory.GhostKer.mu_dvd_of_ghost
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:34:58.21178+00:00
-- url     : https://prove2.me/theorems/bb3685f2-ae02-5256-87a0-a263ada2f95d
-- title:
--   Ghost Ker: mu dvd of ghost
-- statement:
--   The Ghost Ker construction uses the mu dvd of ghost property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfTeichmullerMinusOneDvdOfGhostComponentsZero.lean#L60-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfTeichmullerMinusOneDvdOfGhostComponentsZero.lean#L60-L90

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_c1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuDvdOfDvdIterates
import Definitions.hex_78.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfTeichmullerMinusOneDvdOfGhostComponentsZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
noncomputable section
open GlobalTheory GlobalTheory.GhostKer

theorem GlobalTheory.GhostKer.mu_dvd_of_ghost : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ a : Ainf p O, (∀ n, ghost p O n a = 0) → Sandwich.mu ε ∣ a := by sorry
