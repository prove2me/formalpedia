-- Prove2me | Theorems.hex_c2.hex_37.Thm_GlobalTheory_AlgWtF_ratHom_surjective
-- name    : GlobalTheory.AlgWtF.ratHom_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:19.836894+00:00
-- url     : https://prove2.me/theorems/c237026b-7617-5754-b042-454246d09bdb
-- title:
--   Alg Wt F: rat Hom surjective
-- statement:
--   The Alg Wt F construction uses the rat Hom surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryRationalPointMatrixHomSurjectiveOnto.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryRationalPointMatrixHomSurjectiveOnto.lean#L29-L36

import Mathlib
import Definitions.hex_60.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IncludeLInjective
import Definitions.hex_85.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRationalPointMatrixHomSurjectiveOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.AlgWtF

theorem GlobalTheory.AlgWtF.ratHom_surjective : ∀ (L : Type) [Field L] [NumberField L] [IsCMField L] (n : ℕ) (γ₀ : GL (Fin n) L),
    γ₀ ∈ GQ0 L n → ∃ γ : GQ L n, GlobalTheory.AlgWtF.ratHom γ = γ₀ := by sorry
