-- Prove2me | Theorems.hex_61.hex_e5.Thm_GlobalTheory_GeoActCompare_coord_frame
-- name    : GlobalTheory.GeoActCompare.coord_frame
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:48:43.450232+00:00
-- url     : https://prove2.me/theorems/61e55acf-71ca-5f20-b412-50b39e330bef
-- title:
--   Geo Act Compare: coord frame
-- statement:
--   The Geo Act Compare construction uses the coord frame property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralAdelicCoordinatesLatticeMod.lean#L144-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralAdelicCoordinatesLatticeMod.lean#L144-L279

import Mathlib
import Definitions.hex_28.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorResIEqResS
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_90.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicCompletionRationalPointsAndApproximation
import Definitions.hex_b8.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralAdelicCoordinatesLatticeMod
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem GlobalTheory.GeoActCompare.coord_frame {O K R' R : Type} [CommRing O] [Field K] [Algebra O K] [CommRing R'] [CommRing R]
    (j : K →+* R') (σ : R' →+* R) (hσ : Function.Bijective σ) (S : Subring R) (o : O →+* S)
    (ho : ∀ b, (o b : R) = σ (j (algebraMap O K b))) {n : ℕ} (β : GL (Fin n) R) (L : Set (Fin n → R'))
    (hL : ∀ z, z ∈ L ↔ ∀ i, (β⁻¹ : GL (Fin n) R).1.mulVec (fun a => σ (z a)) i ∈ S)
    (M : ℕ) (hM : (M : K) ≠ 0) (A : K → Prop) (hA : ∀ (b : O) (a : K), A a → A (algebraMap O K b * a))
    (t a₀ : K) (m : O) (ha₀ : A a₀) (h1 : (1 : K) = M * algebraMap O K m + t * a₀)
    (ht : ∀ a, A a → ∃ b : O, t * a = algebraMap O K b) (N : AddSubgroup (Fin n → R'))
    (hN : N = AddSubgroup.closure {w | ∃ a, A a ∧ ∃ z ∈ L, w = fun i => j a * z i})
    {La : Type} [AddCommGroup La] [Module O La] (ι : La →ₗ[O] (Fin n → K)) (hinj : Function.Injective ι)
    (hrat : ∀ v : Fin n → K, (fun i => j (v i)) ∈ N ↔ v ∈ LinearMap.range ι)
    (happ : ∀ z ∈ N, ∃ x ∈ LinearMap.range ι, ∃ w ∈ N, z = (fun i => j (x i)) + M • w)
    (hj : Function.Injective j) :
    ∃ ρ : La →+ (Fin n → S), (∀ (b : O) (a : La), ρ (b • a) = o b • ρ a) ∧
      (∀ s : Fin n → S, ∃ (a : La) (s' : Fin n → S), s = ρ a + M • s') ∧
      (∀ I J : Ideal O, I * J = Ideal.span {(M : O)} → ∀ a : La, (∀ i, ρ a i ∈ I.map o) →
        a ∈ I • (⊤ : Submodule O La)) ∧
      ∀ (κ : Matrix (Fin n) (Fin n) R') (y : Matrix (Fin n) (Fin n) S),
        κ.map σ = β.1 * y.map S.subtype * (β⁻¹ : GL (Fin n) R).1 → ∀ a a' : La,
        (∃ w ∈ N, κ *ᵥ (fun i => j (ι a i)) - (fun i => j (ι a' i)) = M • w) ↔
          ∃ s : Fin n → S, y *ᵥ ρ a - ρ a' = M • s := by sorry
