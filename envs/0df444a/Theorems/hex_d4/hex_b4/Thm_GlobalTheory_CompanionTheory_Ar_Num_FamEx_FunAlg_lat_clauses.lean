-- Prove2me | Theorems.hex_d4.hex_b4.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_FunAlg_lat_clauses
-- name    : GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.lat_clauses
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T11:19:57.166148+00:00
-- url     : https://prove2.me/theorems/d4b4a501-f000-5168-a924-663ed3a9a8f3
-- title:
--   Fun Alg: lat clauses
-- statement:
--   The Fun Alg construction uses the lat clauses property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L190-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MulMemSqOfSmulEqZero.lean#L190-L249

import Mathlib
import Definitions.hex_cc.hex_39.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TranslateMemIndOrder
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_e2.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeOfFiniteProjective
import Definitions.hex_ae.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MulMemSqOfSmulEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] (R : Subalgebra o Ω) {T W : Type} [CommGroup T]

theorem GlobalTheory.CompanionTheory.Ar.Num.FamEx.FunAlg.lat_clauses [Finite T] [Fintype W] {A : Subalgebra R (T → R)} (hA : IsHopfOrder A)
    (toN : W → T) (fromN : T → W) (hft : ∀ a, fromN (toN a) = a)
    (hst : ∀ f ∈ A, (fun t => f (toN (fromN t))) ∈ A) (c : R) (hc : (c : Ω) ≠ 0)
    (hfull : ∀ f : T → R, c • f ∈ A) (M : AddSubgroup (W → Ω))
    (hM : ∀ g, g ∈ M ↔ ∃ f ∈ A, ∀ a, ((f (toN a) : R) : Ω) = g a) :
    LocFree R (Fintype.card W) M ∧ M ≤ stdLat R W ∧ (∀ h ∈ stdLat R W, (c : Ω) • h ∈ M) ∧
      (1 : W → Ω) ∈ M := by sorry
