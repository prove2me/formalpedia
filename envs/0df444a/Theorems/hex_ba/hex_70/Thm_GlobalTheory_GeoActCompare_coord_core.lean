-- Prove2me | Theorems.hex_ba.hex_70.Thm_GlobalTheory_GeoActCompare_coord_core
-- name    : GlobalTheory.GeoActCompare.coord_core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:49:00.915121+00:00
-- url     : https://prove2.me/theorems/ba706c51-d917-57f2-8076-ab0a01ce4943
-- title:
--   Geo Act Compare: coord core
-- statement:
--   The Geo Act Compare construction uses the coord core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralAdelicCoordinatesLatticeMod.lean#L16-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralAdelicCoordinatesLatticeMod.lean#L16-L116

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_b8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeMod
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
open GlobalTheory GlobalTheory.GeoActCompare
open scoped TensorProduct Matrix nonZeroDivisors

theorem GlobalTheory.GeoActCompare.coord_core {O R : Type} [CommRing O] [CommRing R] (S : Subring R) (o : O →+* S) {n : ℕ} (M : ℕ)
    (hM : ∀ x : R, M • x = 0 → x = 0) (t a₀ : R) (m : O) (h1 : (1 : R) = M * (o m : R) + t * a₀)
    (N : AddSubgroup (Fin n → R)) (hN1 : ∀ w ∈ N, ∀ i, t * w i ∈ S)
    (hN2 : ∀ s : Fin n → S, (fun i => a₀ * (s i : R)) ∈ N)
    (hN3 : ∀ (b : O), ∀ w ∈ N, (fun i => (o b : R) * w i) ∈ N)
    (hN4 : ∀ (y : Matrix (Fin n) (Fin n) S), ∀ w ∈ N, (y.map S.subtype) *ᵥ w ∈ N)
    {La : Type} [AddCommGroup La] [Module O La] (φ : La →+ (Fin n → R))
    (hφ : ∀ (b : O) (a : La), φ (b • a) = fun i => (o b : R) * φ a i) (hinj : Function.Injective φ)
    (hmem : ∀ a, φ a ∈ N) (happ : ∀ z ∈ N, ∃ a, ∃ w ∈ N, z = φ a + M • w)
    (hrat : ∀ a, ∀ w ∈ N, φ a = M • w → ∃ a', a = M • a') :
    ∃ ρ : La →+ (Fin n → S), (∀ (b : O) (a : La), ρ (b • a) = o b • ρ a) ∧
      (∀ s : Fin n → S, ∃ (a : La) (s' : Fin n → S), s = ρ a + M • s') ∧
      (∀ I J : Ideal O, I * J = Ideal.span {(M : O)} → ∀ a : La, (∀ i, ρ a i ∈ I.map o) →
        a ∈ I • (⊤ : Submodule O La)) ∧
      ∀ (y : Matrix (Fin n) (Fin n) S) (a a' : La),
        (∃ w ∈ N, (y.map S.subtype) *ᵥ φ a - φ a' = M • w) ↔ ∃ s : Fin n → S, y *ᵥ ρ a - ρ a' = M • s := by sorry
