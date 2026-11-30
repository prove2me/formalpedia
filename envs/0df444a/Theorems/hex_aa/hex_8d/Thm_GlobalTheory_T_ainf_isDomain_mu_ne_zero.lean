-- Prove2me | Theorems.hex_aa.hex_8d.Thm_GlobalTheory_T_ainf_isDomain_mu_ne_zero
-- name    : GlobalTheory.T.ainf_isDomain_mu_ne_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:11:10.592324+00:00
-- url     : https://prove2.me/theorems/aa8dcb94-4c6d-438f-bc8e-af318bcc6240
-- title:
--   T: ainf is Domain mu ne zero
-- statement:
--   The T construction uses the ainf is Domain mu ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfIsDomainMuNeZeroStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AinfIsDomainMuNeZeroStatement.lean#L7-L8

import Mathlib
import Definitions.hex_6b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfIsDomainMuNeZero
import Mathlib
import Definitions.hex_84.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SandwichMaps
import Definitions.hex_90.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfIsDomainMuNeZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ainf_isDomain_mu_ne_zero : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O], v.Integers O → ∀ (ε : PreTilt O p), IsPrimitiveRoot (GlobalTheory.Sandwich.root ε).untilt p → IsDomain (Ainf p O) ∧ mu ε ≠ 0 := by sorry
