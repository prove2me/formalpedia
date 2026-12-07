-- Prove2me | Theorems.hex_89.hex_f7.Thm_GlobalTheory_BRing_complete
-- name    : GlobalTheory.BRing.complete
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:20:48.617964+00:00
-- url     : https://prove2.me/theorems/89f7474d-768d-5d9f-85fd-13a858f206a2
-- title:
--   BRing: complete
-- statement:
--   The BRing construction uses the complete property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBFrame.lean#L72-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBFrame.lean#L72-L123

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_e3.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvdOfEqZero
import Definitions.hex_4a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBFrame
import Theorems.hex_25.hex_df.Thm_GlobalTheory_PrincipalCompletion_complete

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

theorem GlobalTheory.BRing.complete (hv : v.Integers O) (hε : IsPrimitiveSystem ε) :
    IsAdicComplete (Ideal.span {(p : BR ε)}) (BR ε) := by sorry
