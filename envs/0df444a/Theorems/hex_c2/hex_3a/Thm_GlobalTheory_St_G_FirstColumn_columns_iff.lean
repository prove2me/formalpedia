-- Prove2me | Theorems.hex_c2.hex_3a.Thm_GlobalTheory_St_G_FirstColumn_columns_iff
-- name    : GlobalTheory.St.G.FirstColumn.columns_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:16:47.376623+00:00
-- url     : https://prove2.me/theorems/c23a5c69-e342-5955-a600-5eee91dca5c1
-- title:
--   First Column: columns iff
-- statement:
--   The First Column construction uses the columns iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianLocalLevelUnitriangularIff.lean#L17-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/HermitianLocalLevelUnitriangularIff.lean#L17-L175

import Mathlib
import Definitions.hex_a0.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SplitPlaceLatticeComponents
import Definitions.hex_d5.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SelfDualAt
import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_16.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalLevelUnitriangularIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.UG Formalism.L2.Forms NumberField IsDedekindDomain Matrix GlobalTheory.St.G
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.FirstColumn
variable {K A : Type} [Field K] [CommRing A] {n : ℕ}

theorem GlobalTheory.St.G.FirstColumn.columns_iff (sp : A ≃+* K × K) (I : Subring A) (Λ : Submodule I (Fin n → A)) (O : Subring K) (g : ℕ)
    (hint : ∀ x, x ∈ I ↔ (sp x).1 ∈ O ∧ (sp x).2 ∈ O)
    (hΛ : ∀ y : Fin n → A, y ∈ Λ ↔ (∃ y₁ ∈ Λ, ∀ b, (sp (y₁ b)).1 = (sp (y b)).1) ∧
      ∃ y₂ ∈ Λ, ∀ b, (sp (y₂ b)).2 = (sp (y b)).2)
    (c : Fin n → Fin n → A) (hc : ∀ j, c j ∈ Λ) (hc2 : ∀ j a, (sp (c j a)).2 = 0)
    (fr fri : Matrix (Fin n) (Fin n) K) (hinv : fri * fr = 1) (hinv' : fr * fri = 1)
    (hfr0 : fr = Matrix.of (fun a j => (sp (c j a)).1))
    (hfr : ∀ x : Fin n → K, (∃ y ∈ Λ, ∀ a, (sp (y a)).1 = x a) ↔ ∀ a, (fri *ᵥ x) a ∈ O)
    (y : Matrix (Fin n) (Fin n) A) (hy : ∀ x ∈ Λ, y *ᵥ x ∈ Λ) :
    (∀ a b, (fri * y.map ((RingHom.fst K K).comp sp.toRingHom) * fr) a b ∈ O) ∧
    ((∀ i : Fin n, InModL Λ g (c '' {j | j.1 < i.1}) ((y - 1) *ᵥ c i)) ↔
      ∀ a b : Fin n, b ≤ a → ∃ w ∈ O,
        (fri * y.map ((RingHom.fst K K).comp sp.toRingHom) * fr) a b - (if a = b then 1 else 0) = (g : K) * w) := by sorry
