-- Prove2me | Theorems.hex_49.hex_ff.Thm_GlobalTheory_LevDet_det_sub_mem_completedIdeal_of_level
-- name    : GlobalTheory.LevDet.det_sub_mem_completedIdeal_of_level
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:29:25.49395+00:00
-- url     : https://prove2.me/theorems/49ff9ac7-495f-52b5-9955-dd1933963e7e
-- title:
--   Lev Det: det sub mem completed Ideal of level
-- statement:
--   The Lev Det construction uses the det sub mem completed Ideal of level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelGroupLatticeCongruence.lean#L114-L318
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LevelGroupLatticeCongruence.lean#L114-L318

import Mathlib
import Definitions.hex_3e.hex_af.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_UniformLevelMultiplicity
import Definitions.hex_94.hex_07.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelLiftConditions
import Definitions.hex_29.hex_81.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_CramerMemAdelicCompletionOfElementSet
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_aa.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLatticeCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open GlobalTheory GlobalTheory.LevDet
open IsDedekindDomain GlobalTheory.AdLat
open scoped TensorProduct Matrix nonZeroDivisors

theorem GlobalTheory.LevDet.det_sub_mem_completedIdeal_of_level (F : Type) {E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) (hfg : L.FG) (hsp : Submodule.span E (L : Set (Fin n → E)) = ⊤)
    (I : Ideal (𝓞 E)) (hI : I ≠ ⊥) {M : Type} [AddCommGroup M] [Module (𝓞 E) M]
    (ι : M →ₗ[𝓞 E] (Fin n → E)) (hinj : Function.Injective ι) (hr : LinearMap.range ι = L)
    (γ : (M ⧸ I • (⊤ : Submodule (𝓞 E) M)) ≃ₗ[𝓞 E] (M ⧸ I • (⊤ : Submodule (𝓞 E) M))) (f : M →ₗ[𝓞 E] M)
    (hf : ∀ v, (I • (⊤ : Submodule (𝓞 E) M)).mkQ (f v) = γ ((I • (⊤ : Submodule (𝓞 E) M)).mkQ v))
    (G : Matrix (Fin n) (Fin n) (RA F E))
    (h : ∀ a : M, G *ᵥ fv F (ι a) - fv F (ι (f a)) ∈ AddSubgroup.closure
      {u | ∃ b ∈ I, ∃ z ∈ hat F (L : Set (Fin n → E)),
        u = fun i => ((1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (b : E) : RA F E) * z i})
    (u : 𝓞 E) (hu : Ideal.Quotient.mk I u =
      ((LinearEquiv.det (γ.extendScalarsOfSurjective (S := 𝓞 E ⧸ I) Ideal.Quotient.mk_surjective) :
        (𝓞 E ⧸ I)ˣ) : 𝓞 E ⧸ I)) :
    G.det - (1 : FiniteAdeleRing (𝓞 F) F) ⊗ₜ[F] (u : E) ∈
      hat1 F ((I : FractionalIdeal (𝓞 E)⁰ E) : Set E) := by sorry
