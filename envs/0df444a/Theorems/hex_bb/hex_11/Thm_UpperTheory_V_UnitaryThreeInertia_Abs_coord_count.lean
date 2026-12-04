-- Prove2me | Theorems.hex_bb.hex_11.Thm_UpperTheory_V_UnitaryThreeInertia_Abs_coord_count
-- name    : UpperTheory.V.UnitaryThreeInertia.Abs.coord_count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T13:50:02.42621+00:00
-- url     : https://prove2.me/theorems/bb116da9-17c6-5cdf-88c3-82c52a292810
-- title:
--   Abs: coord count
-- statement:
--   The Abs construction uses the coord count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AbsCoord.lean#L68-L279
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/UnitaryThreeDeformations/AbsCoord.lean#L68-L279

import Definitions.hex_3c.hex_5f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsDefs
import Definitions.hex_c7.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_LengthLeCotLenOfInjectiveTangentMap
import Definitions.hex_a7.hex_ef.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsWeightedEquationsPresentingKer
import Definitions.hex_cf.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_ExistsCoverWithDistinctOrbitRepresentatives
import Definitions.hex_40.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_SmoothPtWeightedGradedAlgebraBasePoint
import Definitions.hex_46.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_SpansCotOfLinearTermsNondegenerate
import Definitions.hex_f7.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_IsWRing
import Definitions.hex_da.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebra_CoMvps
import Definitions.hex_a7.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeDeformations_AbsCoord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing MvPowerSeries UpperTheory.V.Alg
open UpperTheory UpperTheory.V UpperTheory.V.UnitaryThreeInertia UpperTheory.V.UnitaryThreeInertia.Abs

theorem UpperTheory.V.UnitaryThreeInertia.Abs.coord_count (hM : LemmaM) (hM' : LemmaM') (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [IsAdicComplete (maximalIdeal O) O] [CharZero O] [Finite (ResidueField O)]
    (K : Type) [Field K] [Algebra O K] [IsAlgClosed K] [FaithfulSMul O K] (v : K → ℝ) (hv : IsNVal O K v)
    (R : Type) [CommRing R] [Algebra O R] (W : WPres O ℤ R) (h : W.HasOrigin)
    (𝒮 : ℤ → Submodule O R) [SetLike.GradedMonoid 𝒮] (h𝒮 : ∀ j, W.part j = 𝒮 j)
    (hwt : ∀ s, -2 ≤ W.wt s ∧ W.wt s ≤ 2)
    (b : ℤ → ℕ) (f : (j : ℤ) → Fin (b j) → MvPowerSeries W.σ O) (hf : ∀ j i, f j i ∈ wtPart O W.wt j)
    (hker : RingHom.ker W.π = Ideal.span (⋃ j, Set.range (f j)))
    (hb : ∀ j : ℤ, (b j : ℤ) + (if j = -1 then -1 else if j = 1 ∨ j = 2 then 1 else 0) ≤ Nat.card {i // W.wt i = j})
    (m1 : ∀ j : ℤ, j ≤ 0 → ∀ d : W.σ → O, (∀ i, W.wt i ≠ j → d i = 0) →
      (∀ f, W.π f = 0 → ∑ i, coeff (Finsupp.single i 1) f * d i = 0) → d = 0)
    (m2 : Module.Finite O (𝒮 0))
    (m3 : ∀ ξ : gradedSub 𝒮 →ₐ[O] K, (∀ j < 0, ∀ x (hx : x ∈ 𝒮 j), ξ ⟨x, le_iSup 𝒮 j hx⟩ = 0) →
      (∀ j > 0, ∀ x (hx : x ∈ 𝒮 j), ξ ⟨x, le_iSup 𝒮 j hx⟩ = 0) →
      ∀ j x (hx : x ∈ 𝒮 j), ξ ⟨x, le_iSup 𝒮 j hx⟩ = algebraMap O K (W.origin h x))
    (m4 : ∀ ξ : gradedSub 𝒮 →ₐ[O] K, ¬ (∀ j < 0, ∀ x (hx : x ∈ 𝒮 j), ξ ⟨x, le_iSup 𝒮 j hx⟩ = 0) →
      ¬ (∀ j > 0, ∀ x (hx : x ∈ 𝒮 j), ξ ⟨x, le_iSup 𝒮 j hx⟩ = 0) →
      ∀ D ∈ PtDer ξ K, ∃ c : K, ∀ (j : ℤ) x (hx : x ∈ 𝒮 j), D ⟨x, le_iSup 𝒮 j hx⟩ = c * j * ξ ⟨x, le_iSup 𝒮 j hx⟩)
    (a : R) (ha : a ∈ 𝒮 0) (ha0 : W.origin h a = 0)
    (m5 : ∀ ξ : gradedSub 𝒮 →ₐ[O] K, ¬ (∀ j < 0, ∀ x (hx : x ∈ 𝒮 j), ξ ⟨x, le_iSup 𝒮 j hx⟩ = 0) →
      ¬ (∀ j > 0, ∀ x (hx : x ∈ 𝒮 j), ξ ⟨x, le_iSup 𝒮 j hx⟩ = 0) → ξ ⟨a, le_iSup 𝒮 0 ha⟩ ≠ 0) :
    ∃ (n : ℕ) (ξ : Fin n → (gradedSub 𝒮 →ₐ[O] K)) (V : ℕ),
      (∀ i, ¬ (∀ j < 0, ∀ x (hx : x ∈ 𝒮 j), ξ i ⟨x, le_iSup 𝒮 j hx⟩ = 0) ∧
        ¬ (∀ j > 0, ∀ x (hx : x ∈ 𝒮 j), ξ i ⟨x, le_iSup 𝒮 j hx⟩ = 0)) ∧
      (∀ i i' (t : Kˣ), (∀ (j : ℤ) x (hx : x ∈ 𝒮 j),
        ξ i' ⟨x, le_iSup 𝒮 j hx⟩ = ((t ^ j : Kˣ) : K) * ξ i ⟨x, le_iSup 𝒮 j hx⟩) → i = i') ∧
      (∀ c : O, c ≠ 0 → ∀ (M : Type) [AddCommGroup M] [Module O M] (d : M →+ (W.σ → O ⧸ Ideal.span {c})),
        Function.Injective d → (∀ μ i, W.wt i ≠ -1 → d μ i = 0) →
        (∀ μ g, W.π g = 0 → ∑ i, coeff (Finsupp.single i 1) g • d μ i = 0) → Module.length O M ≤ V) ∧
      (V : ℝ) ≤ 2 * ∑ i, v (ξ i ⟨a, le_iSup 𝒮 0 ha⟩) := by sorry
