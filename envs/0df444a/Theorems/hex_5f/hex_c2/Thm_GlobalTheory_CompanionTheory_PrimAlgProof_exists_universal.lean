-- Prove2me | Theorems.hex_5f.hex_c2.Thm_GlobalTheory_CompanionTheory_PrimAlgProof_exists_universal
-- name    : GlobalTheory.CompanionTheory.PrimAlgProof.exists_universal
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:19.195148+00:00
-- url     : https://prove2.me/theorems/5fc2c839-1274-5991-87d0-141eeca13c67
-- title:
--   Prim Alg Proof: exists universal
-- statement:
--   The Prim Alg Proof construction uses the exists universal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitOneSubPow.lean#L14-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsUnitOneSubPow.lean#L14-L42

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

theorem GlobalTheory.CompanionTheory.PrimAlgProof.exists_universal (q : ℕ) [NeZero q] :
    ∃ (R : Type) (_ : CommRing R) (_ : IsDomain R) (ξ : R), IsPrimitiveRoot ξ q ∧
      ∀ (A : Type) [CommRing A] (z : A), aeval z (cyclotomic q ℤ) = 0 →
        ∃ φ : R →+* A, φ ξ = z := by sorry
