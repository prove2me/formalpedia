-- Prove2me | Theorems.hex_7c.hex_c2.Thm_GlobalTheory_Mem_ClassFinite_exists_finite_translates
-- name    : GlobalTheory.Mem.ClassFinite.exists_finite_translates
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:48:49.612506+00:00
-- url     : https://prove2.me/theorems/7cc2de6d-7048-59a6-873d-69baa57c153b
-- title:
--   Class Finite: exists finite translates
-- statement:
--   The Class Finite construction uses the exists finite translates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteClassSetHermitianUnitaryOpenLevel.lean#L239-L290
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteClassSetHermitianUnitaryOpenLevel.lean#L239-L290

import Mathlib
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CdScaleTieIff
import Definitions.hex_74.hex_48.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AdelicLattices__ExistsFiniteUnitaryClassesOfDualEqSmul_87ddafdad67ddc06
import Definitions.hex_00.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletedLatticeStabilizerCompactOpen
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_57.hex_18.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicHermitianFormGaloisMemOfMemCompletion
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.Mem.Vol
open scoped TensorProduct
open GlobalTheory.AdLat
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.ClassFinite
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}

theorem GlobalTheory.Mem.ClassFinite.exists_finite_translates [IsCMField E] (c : E ≃ₐ[F] E) (hc : ∀ x, c x = IsCMField.complexConj E x)
    (G : Matrix (Fin n) (Fin n) E) (hG : ∀ a b, c (G a b) = G b a) (hdet : G.det ≠ 0) {α : Type}
    (g : α → GL (Fin n) (RA F E))
    (hg : ∀ a x y, hermA c G ((g a).1 *ᵥ x) ((g a).1 *ᵥ y) = hermA c G x y) :
    ∃ S : Set α, S.Finite ∧ ∀ a, ∃ s ∈ S, ∃ γ : GL (Fin n) E,
      (∀ x y, ReciprocityTheory.ChartRestriction.G.FD.herm G (γ.1 *ᵥ x) (γ.1 *ᵥ y) = ReciprocityTheory.ChartRestriction.G.FD.herm G x y) ∧
      ∀ z ∈ hat F (intLat E n : Set (Fin n → E)),
        ((g s)⁻¹ * (Formalism.UG.bc (inclR (F := F) (FiniteAdeleRing (𝓞 F) F)) γ * g a)).1 *ᵥ z ∈
          hat F (intLat E n : Set (Fin n → E)) := by sorry
