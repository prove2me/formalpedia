-- Prove2me | Theorems.hex_c3.hex_8a.Thm_GlobalTheory_Mem_ClassFinite_exists_int_bound
-- name    : GlobalTheory.Mem.ClassFinite.exists_int_bound
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:48:50.592728+00:00
-- url     : https://prove2.me/theorems/c38a1dd7-be2e-5df9-abd3-44932da324d2
-- title:
--   Class Finite: exists int bound
-- statement:
--   The Class Finite construction uses the exists int bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteClassSetHermitianUnitaryOpenLevel.lean#L169-L215
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/FiniteClassSetHermitianUnitaryOpenLevel.lean#L169-L215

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

theorem GlobalTheory.Mem.ClassFinite.exists_int_bound (c : E ≃ₐ[F] E) (G : Matrix (Fin n) (Fin n) E) (hG : G.det ≠ 0) :
    ∃ N : ℤ, N ≠ 0 ∧
      (∀ z ∈ hat F (intLat E n : Set (Fin n → E)), ∀ w ∈ hat F (intLat E n : Set (Fin n → E)),
        ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (N : E)) * hermA c G z w ∈ hat1 F (intSet E)) ∧
      ∀ z : Fin n → RA F E, (∀ w ∈ hat F (intLat E n : Set (Fin n → E)), hermA c G z w ∈ hat1 F (intSet E)) →
        ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (N : E) : RA F E) • z ∈ hat F (intLat E n : Set (Fin n → E)) := by sorry
