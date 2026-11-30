-- Prove2me | Theorems.hex_b3.hex_36.Thm_GlobalTheory_OddGenus_exists_orthonormal_perp
-- name    : GlobalTheory.OddGenus.exists_orthonormal_perp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T01:29:43.121929+00:00
-- url     : https://prove2.me/theorems/b336a87b-218a-4f7d-98ed-aa7fc7c59e66
-- title:
--   Odd Genus: exists orthonormal perp
-- statement:
--   The Odd Genus construction uses the exists orthonormal perp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StandardPairLatticeLocallyOrthonormalBasis.lean#L19-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/StandardPairLatticeLocallyOrthonormalBasis.lean#L19-L48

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

theorem GlobalTheory.OddGenus.exists_orthonormal_perp : ∀ (K V : Type) [Field K] [CharZero K] [AddCommGroup V] [Module K V] (σ : K →+* K) (h : V →ₗ[K] V →ₛₗ[σ] K), (∀ x y : V, h y x = σ (h x y)) → (∀ x : V, h x x = 0 → x = 0) → ∀ (W : Submodule K V) (n : ℕ) (e : Fin (n + 1) → V) (z : V), (∀ i, e i ∈ W) → (∀ i j, h (e i) (e j) = if i = j then 1 else 0) → z ∈ W → h z z = 1 → ∃ e' : Fin n → V, (∀ i, e' i ∈ W) ∧ (∀ i j, h (e' i) (e' j) = if i = j then 1 else 0) ∧ ∀ i, h (e' i) z = 0 := by sorry
