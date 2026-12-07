-- Prove2me | Theorems.hex_94.hex_ef.Thm_GlobalTheory_PDivLat_prismaticDieudonneHodgeAt_of_hasDatum
-- name    : GlobalTheory.PDivLat.prismaticDieudonneHodgeAt_of_hasDatum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T23:08:44.511878+00:00
-- url     : https://prove2.me/theorems/94efbabc-40bf-5e7d-9f3b-f986ce2454da
-- title:
--   PDiv Lat: prismatic Dieudonne Hodge At of has Datum
-- statement:
--   The PDiv Lat construction uses the prismatic Dieudonne Hodge At of has Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismaticDieudonneHodgeOfHodgeTateDatum.lean#L25-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrismaticDieudonneHodgeOfHodgeTateDatum.lean#L25-L111

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_55.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_MemSmulOfTmulEqZero
import Definitions.hex_1d.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_SemilinearFactorsThroughReduction
import Definitions.hex_40.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AinfHodgeTateLatticeConstQpModZpEquivStatement
import Definitions.hex_3a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueMuPInfinityHodgeTateLatticeMapStatement
import Definitions.hex_a7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivisibleGroupLatticeFreeRankHeightStatement
import Definitions.hex_6f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHodgeSequenceFirstMapLatticeStatement
import Definitions.hex_72.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PDivGroupHodgeTateFirstMapNaturalStatement
import Definitions.hex_10.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateSeparatesDualLieGhostComponentStatement
import Definitions.hex_94.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeTateLatticeMuPInfinityFreeRankOneStatement
import Definitions.hex_55.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusHodgeTateLatticeAinfStatement
import Definitions.hex_3a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrismaticDieudonneHodgeOfHodgeTateDatum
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
set_option maxHeartbeats 2000000

theorem GlobalTheory.PDivLat.prismaticDieudonneHodgeAt_of_hasDatum : ∀ (p : ℕ) [Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C] (v : Valuation C NNReal) (O : Type) [CommRing O] [Algebra O C] [Fact ¬IsUnit (p : O)] [IsAdicComplete (Ideal.span {(p : O)}) O] [IsDomain O], v.Integers O → ∀ (ε : PreTilt O p) (hε : IsPrimitiveSystem ε), (∀ G : PDivGroup p O, HasDatum hε G) → GlobalTheory.Published.PrismaticDieudonneHodgeAt ε := by sorry
