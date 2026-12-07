-- Prove2me | Theorems.hex_7d.hex_4d.Thm_GlobalTheory_PDivLat_HodgeNat_ghost_mu_eq_zero
-- name    : GlobalTheory.PDivLat.HodgeNat.ghost_mu_eq_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:58:40.712868+00:00
-- url     : https://prove2.me/theorems/7d4df054-f401-59bb-b521-6cbe279a492d
-- title:
--   Hodge Nat: ghost mu eq zero
-- statement:
--   The Hodge Nat construction uses the ghost mu eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupHodgeTateFirstMapNatural.lean#L20-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PDivGroupHodgeTateFirstMapNatural.lean#L20-L28

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_a7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupLatticeFreeRankHeightStatement
import Definitions.hex_fb.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupExistsSmulMemSpanDlogStatement
import Definitions.hex_0c.hex_90.Def_ReciprocityTheory_DualLattices_ExistsPrimitiveRoot
import Definitions.hex_fd.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupHodgeTateFirstMapNatural
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.PDivLat GlobalTheory.PDivLat.HodgeNat
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

theorem GlobalTheory.PDivLat.HodgeNat.ghost_mu_eq_zero [IsDomain O] {ε : PreTilt O p} (hε : IsPrimitiveSystem ε) (n : ℕ) :
    ghost p O n (Sandwich.mu ε) = 0 := by sorry
