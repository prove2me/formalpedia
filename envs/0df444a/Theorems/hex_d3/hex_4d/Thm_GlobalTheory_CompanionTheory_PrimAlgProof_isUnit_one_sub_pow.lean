-- Prove2me | Theorems.hex_d3.hex_4d.Thm_GlobalTheory_CompanionTheory_PrimAlgProof_isUnit_one_sub_pow
-- name    : GlobalTheory.CompanionTheory.PrimAlgProof.isUnit_one_sub_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:16.302158+00:00
-- url     : https://prove2.me/theorems/d34d7027-792c-59d1-95bc-476a49e47c04
-- title:
--   Prim Alg Proof: is Unit one sub pow
-- statement:
--   The Prim Alg Proof construction uses the is Unit one sub pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitOneSubPow.lean#L85-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitOneSubPow.lean#L85-L95

import Mathlib
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_ea.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitOneSubPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PrimAlgProof
open Polynomial

theorem GlobalTheory.CompanionTheory.PrimAlgProof.isUnit_one_sub_pow {R A : Type} [CommRing R] [IsDomain R] [CommRing A] (n : ℕ) {ξ : R}
    (hξ : IsPrimitiveRoot ξ (n + 1)) (φ : R →+* A) (hu : IsUnit ((n + 1 : ℕ) : A))
    (k : ℕ) (hk : k < n) : IsUnit (1 - φ ξ ^ (k + 1)) := by sorry
