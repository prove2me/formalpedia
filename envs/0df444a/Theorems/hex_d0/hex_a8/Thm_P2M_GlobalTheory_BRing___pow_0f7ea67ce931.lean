-- Prove2me | Theorems.hex_d0.hex_a8.Thm_P2M_GlobalTheory_BRing___pow_0f7ea67ce931
-- name    : P2M_GlobalTheory_BRing___pow_0f7ea67ce931
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:25:56.399001+00:00
-- url     : https://prove2.me/theorems/d0a8b44a-8dd7-584d-98b2-378f200ea62c
-- title:
--   P2 M Global Theory BRing   pow 0f7ea67ce931: P2 M Global Theory BRing   pow 0f7ea67ce931
-- statement:
--   The P2 M Global Theory BRing   pow 0f7ea67ce931 construction uses the P2 M Global Theory BRing   pow 0f7ea67ce931 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBFrame.lean#L142-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBFrame.lean#L142-L150

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_e3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfEqZero
import Definitions.hex_4a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Polynomial WittVector GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
open GlobalTheory GlobalTheory.BRing
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]
  {C : Type} [Field C] [IsAlgClosed C] [CharZero C] {v : Valuation C NNReal} [Algebra O C]
  {ε : PreTilt O p}

theorem P2M_GlobalTheory_BRing___pow_0f7ea67ce931 (b : BR ε) : (p : BR ε) ∣ σ ε b - b ^ p := by sorry

alias «GlobalTheory».«BRing».«σ_pow» := P2M_GlobalTheory_BRing___pow_0f7ea67ce931
