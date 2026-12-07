-- Prove2me | Theorems.hex_90.hex_1c.Thm_P2M_GlobalTheory_PDivLat_ConstMu_frobenius_mu__787ca8871bc4
-- name    : P2M_GlobalTheory_PDivLat_ConstMu_frobenius_mu__787ca8871bc4
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:09:39.010714+00:00
-- url     : https://prove2.me/theorems/901cad2c-3a32-5983-a327-112043f86e7a
-- title:
--   P2 M Global Theory PDiv Lat Const Mu frobenius mu  787ca8871bc4: P2 M Global Theory PDiv Lat Const Mu frobenius mu  787ca8871bc4
-- statement:
--   The P2 M Global Theory PDiv Lat Const Mu frobenius mu  787ca8871bc4 construction uses the P2 M Global Theory PDiv Lat Const Mu frobenius mu  787ca8871bc4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueMuPInfinityHodgeTateLatticeMap.lean#L26-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueMuPInfinityHodgeTateLatticeMap.lean#L26-L29

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_40.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfHodgeTateLatticeConstQpModZpEquivStatement
import Definitions.hex_94.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeMuPInfinityFreeRankOneStatement
import Definitions.hex_b5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePadicOfFrobeniusEigenAinfStatement
import Definitions.hex_f3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueMuPInfinityHodgeTateLatticeMap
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

theorem P2M_GlobalTheory_PDivLat_ConstMu_frobenius_mu__787ca8871bc4 {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] (ε : PreTilt O p) :
    WittVector.frobenius (Sandwich.mu ε) = WittVector.frobenius (xi ε) * Sandwich.mu ε := by sorry

alias «GlobalTheory».«PDivLat».«ConstMu».«frobenius_mu'» := P2M_GlobalTheory_PDivLat_ConstMu_frobenius_mu__787ca8871bc4
