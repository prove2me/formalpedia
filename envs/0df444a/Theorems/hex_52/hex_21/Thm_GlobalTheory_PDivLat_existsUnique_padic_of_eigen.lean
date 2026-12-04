-- Prove2me | Theorems.hex_52.hex_21.Thm_GlobalTheory_PDivLat_existsUnique_padic_of_eigen
-- name    : GlobalTheory.PDivLat.existsUnique_padic_of_eigen
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:55:27.222496+00:00
-- url     : https://prove2.me/theorems/5221c7c1-a640-5b29-a29f-0502ea7fe135
-- title:
--   PDiv Lat: exists Unique padic of eigen
-- statement:
--   The PDiv Lat construction uses the exists Unique padic of eigen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniquePadicOfFrobeniusEigenAinf.lean#L14-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniquePadicOfFrobeniusEigenAinf.lean#L14-L29

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_fc.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMixedTsub
import Definitions.hex_67.hex_5d.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Divisibility__PrismaticFilteredAtOfIntegersAt_fd408b36d6932f8b
import Definitions.hex_7e.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniquePadicOfFrobeniusEigenAinf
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
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.PDivLat

theorem GlobalTheory.PDivLat.existsUnique_padic_of_eigen : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)]
    [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O →
    ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), ∀ a : Ainf p O,
      WittVector.frobenius a = WittVector.frobenius (xi ε) * a →
        ∃! c : ℤ_[p], ofPadic p O c * Sandwich.mu ε = a := by sorry
