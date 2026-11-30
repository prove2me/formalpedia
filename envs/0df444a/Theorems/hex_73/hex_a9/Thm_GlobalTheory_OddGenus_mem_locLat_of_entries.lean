-- Prove2me | Theorems.hex_73.hex_a9.Thm_GlobalTheory_OddGenus_mem_locLat_of_entries
-- name    : GlobalTheory.OddGenus.mem_locLat_of_entries
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:04:00.852334+00:00
-- url     : https://prove2.me/theorems/73a9bb4e-39a8-56e2-b2a6-df2647c7de54
-- title:
--   Odd Genus: mem loc Lat of entries
-- statement:
--   The Odd Genus construction uses the mem loc Lat of entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StandardPairLatticeLocallyOrthonormalBasis.lean#L405-L413
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StandardPairLatticeLocallyOrthonormalBasis.lean#L405-L413

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_ba.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_HostRank
import Definitions.hex_e3.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitNormOfSelfDualHermitianLatticeStatement
import Definitions.hex_1b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelfDualHermitianLatticeExistsNormOneModStatement
import Definitions.hex_d4.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HermitianLatticeNormOneOfNormOneModPrimeStatement
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsOrthonormalHermitianOfDiagPosIsSquareStatement
import Definitions.hex_a4.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharacterTrivialNearOneStatement
import Definitions.hex_49.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardPairLatticeLocallyOrthonormalBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.OddGenus

theorem GlobalTheory.OddGenus.mem_locLat_of_entries (D : D7) (N N' p : ℕ) (x : Matrix (Fin N') (Fin N) D.host.E)
    (hx : ∀ i j, ∃ s : ℕ, Nat.Coprime s p ∧ (s : D.host.E) * x i j ∈ D.host.AA0) :
    x ∈ locLat D N N' p := by sorry
