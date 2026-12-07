-- Prove2me | Theorems.hex_c1.hex_2d.Thm_GlobalTheory_PDivLat_ConstMu_frobenius_ofPadic
-- name    : GlobalTheory.PDivLat.ConstMu.frobenius_ofPadic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:09:52.169735+00:00
-- url     : https://prove2.me/theorems/c12d55c0-1247-506b-b5a7-94fb53714a90
-- title:
--   Const Mu: frobenius of Padic
-- statement:
--   The Const Mu construction uses the frobenius of Padic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueMuPInfinityHodgeTateLatticeMap.lean#L11-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueMuPInfinityHodgeTateLatticeMap.lean#L11-L17

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_40.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfHodgeTateLatticeConstQpModZpEquivStatement
import Definitions.hex_94.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeMuPInfinityFreeRankOneStatement
import Definitions.hex_b5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePadicOfFrobeniusEigenAinfStatement
import Definitions.hex_f3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueMuPInfinityHodgeTateLatticeMap
import Theorems.hex_18.hex_b8.Thm_GlobalTheory_PDivLat_frobenius_ofPadic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.PDivLat GlobalTheory.PDivLat.ConstMu

theorem GlobalTheory.PDivLat.ConstMu.frobenius_ofPadic {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (c : ℤ_[p]) :
    WittVector.frobenius (ofPadic p O c) = ofPadic p O c := by sorry
