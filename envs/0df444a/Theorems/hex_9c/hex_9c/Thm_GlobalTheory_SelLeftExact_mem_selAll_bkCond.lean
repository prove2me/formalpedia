-- Prove2me | Theorems.hex_9c.hex_9c.Thm_GlobalTheory_SelLeftExact_mem_selAll_bkCond
-- name    : GlobalTheory.SelLeftExact.mem_selAll_bkCond
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T14:16:08.699332+00:00
-- url     : https://prove2.me/theorems/9c9c646c-57df-58b0-9701-b994a779234e
-- title:
--   Sel Left Exact: mem sel All bk Cond
-- statement:
--   The Sel Left Exact construction uses the mem sel All bk Cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerFunctorLeftExactTorsionCoefficients.lean#L95-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SelmerFunctorLeftExactTorsionCoefficients.lean#L95-L118

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_27.hex_21.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNineTermTransgressionZeroApply_433ca0b5d42a991a
import Definitions.hex_21.hex_6c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__CohDimTwoLocalOfLocalFiniteness_b2c2e165733ad400
import Definitions.hex_6b.hex_81.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousCycMod_abd9886c27059cc0
import Definitions.hex_79.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SelmerFunctorLeftExactTorsionCoefficients
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun GlobalTheory.Published
open GlobalTheory GlobalTheory.SelLeftExact

theorem GlobalTheory.SelLeftExact.mem_selAll_bkCond {F Ω : Type} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
    {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M] [TopologicalSpace M]
    [IsTopologicalAddGroup M] [ContinuousConstSMul R M] (ρ : Representation R (G F Ω) M) (A : Formalism.GaloisCohomology.Places F Ω)
    (l : ℕ) (S : Set (HeightOneSpectrum (𝓞 F))) (L : ∀ v, Submodule R (H1 (ρ.comp (Dec (F := F) (A.1 v)).subtype)))
    (x : H1 ρ) :
    x ∈ Formalism.GaloisCohomology.SelAll ρ A (Formalism.GaloisCohomology.bkCond ρ A l S L) ↔
      (∀ v, v ∈ placesOver F l → resH1 ρ (Dec (F := F) (A.1 v)).subtype continuous_subtype_val x ∈ L v) ∧
      ∀ v, v ∉ placesOver F l → v ∉ S → resH1 ρ (Dec (F := F) (A.1 v)).subtype continuous_subtype_val x ∈
        H1ur (ρ.comp (Dec (F := F) (A.1 v)).subtype) ((Ine (F := F) (A.1 v)).subgroupOf (Dec (F := F) (A.1 v))) := by sorry
