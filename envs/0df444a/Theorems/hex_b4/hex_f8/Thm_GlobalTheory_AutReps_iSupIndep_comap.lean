-- Prove2me | Theorems.hex_b4.hex_f8.Thm_GlobalTheory_AutReps_iSupIndep_comap
-- name    : GlobalTheory.AutReps.iSupIndep_comap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:05:01.800992+00:00
-- url     : https://prove2.me/theorems/b4f872fc-ddb7-5747-b275-5b0aaa9f6733
-- title:
--   Aut Reps: i Sup Indep comap
-- statement:
--   The Aut Reps construction uses the i Sup Indep comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicModularFormsIrreducibleDecomposition.lean#L18-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/AlgebraicModularFormsIrreducibleDecomposition.lean#L18-L33

import Mathlib
import Definitions.hex_fe.hex_34.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingSpecNormalisedCharacterEq
import Definitions.hex_80.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeSpacesOrthogonalOfClassSumInnerStatement
import Definitions.hex_28.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AlgebraicModularFormsIrreducibleDecomposition
import Theorems.hex_68.hex_01.Thm_Formalism_L2_DIV_iSupIndep_comap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.AutReps
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]

theorem GlobalTheory.AutReps.iSupIndep_comap {ι : Type} {f : M →ₗ[ℂ] N} (hf : Function.Injective f) {A : ι → Submodule ℂ N}
    (hA : iSupIndep A) : iSupIndep (fun i => (A i).comap f) := by sorry
