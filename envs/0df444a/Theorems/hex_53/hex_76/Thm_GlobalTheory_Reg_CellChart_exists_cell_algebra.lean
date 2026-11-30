-- Prove2me | Theorems.hex_53.hex_76.Thm_GlobalTheory_Reg_CellChart_exists_cell_algebra
-- name    : GlobalTheory.Reg.CellChart.exists_cell_algebra
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T09:00:57.886228+00:00
-- url     : https://prove2.me/theorems/5376e3b8-b58b-418b-8c9a-bf9b21babc77
-- title:
--   Cell Chart: exists cell algebra
-- statement:
--   The Cell Chart construction uses the exists cell algebra property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFractionField.lean#L118-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsFractionField.lean#L118-L392

import Mathlib
import Definitions.hex_25.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_RankOfQuasiIdem
import Definitions.hex_c7.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFractionField
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.CellChart
set_option maxHeartbeats 400000

theorem GlobalTheory.Reg.CellChart.exists_cell_algebra (K O A T : Type) [Field K] [CommRing O] [IsDomain O] [Algebra O K] [IsFractionRing O K]
    [CommRing A] [IsDomain A] [Finite T] (α : O →+* A) (hft : α.FiniteType) (hinj : Function.Injective α)
    (es : Finset A) (hes : ∀ e ∈ es, e ≠ 0) (hne : es.Nonempty) (n : ℕ) (r : T → ℕ)
    (ix : ∀ τ, Fin (r τ) ↪ Fin n) (N : T → O) (hN : ∀ τ, N τ ≠ 0) (p : T → Matrix (Fin n) (Fin n) A)
    (hpp : ∀ (L : Type) [Field L] [Algebra K L] (f : A →+* L), f.comp α = (algebraMap K L).comp (algebraMap O K) →
      ∀ τ, (p τ).map f * (p τ).map f = f (α (N τ)) • (p τ).map f)
    (hrk : ∀ (L : Type) [Field L] [Algebra K L] (f : A →+* L), f.comp α = (algebraMap K L).comp (algebraMap O K) →
      ∀ e ∈ es, f e ≠ 0 → ∀ τ, ((p τ).map f).rank = r τ)
    (hsm : ∀ e ∈ es, ∀ (R : Type) [CommRing R] [Algebra K R] (f : A →+* R),
      f.comp α = (algebraMap K R).comp (algebraMap O K) → IsUnit (f e) → ∀ d : A, Function.Injective f →
      IsUnit (f d) → (∀ x : R, ∃ (a : A) (k : K) (m : ℕ), x * f (e * d) ^ m = algebraMap K R k * f a) →
      Algebra.Smooth K R)
    (κ₀ : ∀ τ, Fin (r τ) → Fin n) (hκ₀ : ∀ τ, ((p τ).submatrix (ix τ) (κ₀ τ)).det ≠ 0) :
    ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra K Ω) (gens es' : Finset Ω) (g : A →+* Ω)
      (u : ∀ τ, Matrix (Fin n) (Fin (r τ)) Ω),
      Subfield.closure (Set.range (algebraMap K Ω) ∪ (gens : Set Ω)) = ⊤ ∧ es'.Nonempty ∧
      (∀ e ∈ es', e ≠ 0 ∧
        e ∈ Subring.closure (Set.range ((algebraMap K Ω).comp (algebraMap O K)) ∪ (gens : Set Ω))) ∧
      (∀ a, g a ∈ Subring.closure (Set.range ((algebraMap K Ω).comp (algebraMap O K)) ∪ (gens : Set Ω))) ∧
      (∀ τ i j, u τ i j ∈ gens) ∧ (∀ x ∈ gens, (∃ a, x = g a) ∨ ∃ τ i j, x = u τ i j) ∧
      (∀ τ, InCell (ix τ) (u τ)) ∧
      (∀ e ∈ es', Algebra.Smooth K (Algebra.adjoin K (insert e⁻¹ (gens : Set Ω))) ∧
        ∃ (fe : A →+* Algebra.adjoin K (insert e⁻¹ (gens : Set Ω)))
          (ue : ∀ τ, Matrix (Fin n) (Fin (r τ)) (Algebra.adjoin K (insert e⁻¹ (gens : Set Ω)))),
          (∀ a, (fe a : Ω) = g a) ∧ (∀ τ i j, (ue τ i j : Ω) = u τ i j) ∧
          fe.comp α = (algebraMap K _).comp (algebraMap O K) ∧ (∃ e₀ ∈ es, IsUnit (fe e₀)) ∧
          (∀ τ, (p τ).map fe * ue τ = fe (α (N τ)) • ue τ) ∧
          ∀ τ x, ((p τ).map fe).mulVec x = fe (α (N τ)) • x → ∃! a, (ue τ).mulVec a = x) ∧
      ∀ (L : Type) [Field L] [Algebra K L] (f : A →+* L), f.comp α = (algebraMap K L).comp (algebraMap O K) →
        ∀ e₀ ∈ es, f e₀ ≠ 0 → ∀ u' : ∀ τ, Matrix (Fin n) (Fin (r τ)) L,
        (∀ τ, (p τ).map f * u' τ = f (α (N τ)) • u' τ) → (∀ τ, InCell (ix τ) (u' τ)) →
        ∃ e ∈ es', ∃ ψ : Algebra.adjoin K (insert e⁻¹ (gens : Set Ω)) →ₐ[K] L,
          (∀ a (h : g a ∈ Algebra.adjoin K (insert e⁻¹ (gens : Set Ω))), ψ ⟨g a, h⟩ = f a) ∧
          ∀ τ i j (h : u τ i j ∈ Algebra.adjoin K (insert e⁻¹ (gens : Set Ω))), ψ ⟨u τ i j, h⟩ = u' τ i j := by sorry
