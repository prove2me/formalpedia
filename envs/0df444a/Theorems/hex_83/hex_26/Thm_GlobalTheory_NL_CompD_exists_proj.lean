-- Prove2me | Theorems.hex_83.hex_26.Thm_GlobalTheory_NL_CompD_exists_proj
-- name    : GlobalTheory.NL.CompD.exists_proj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T15:22:32.502002+00:00
-- url     : https://prove2.me/theorems/832695f2-5690-5cbe-9a0f-8107f9b3806b
-- title:
--   Comp D: exists proj
-- statement:
--   The Comp D construction uses the exists proj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamComponentWachLetterBasisFiltration.lean#L15-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DeRhamComponentWachLetterBasisFiltration.lean#L15-L57

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_ab.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankDcrisLetterDeRhamComponentEqDim
import Definitions.hex_e9.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedSubfieldLeCyclotomicExt
import Definitions.hex_43.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsDeRhamOfIsCrystallineSpan
import Definitions.hex_76.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriods
import Definitions.hex_00.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComponentWachLetterBasisFiltration
import Theorems.hex_9d.hex_7d.Thm_GlobalTheory_FontCmp_exists_proj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Module
noncomputable section
open GlobalTheory GlobalTheory.NL GlobalTheory.NL.CompD

theorem GlobalTheory.NL.CompD.exists_proj {F K L M : Type} [Field F] [Field K] [Field L] [Algebra F K] [Algebra F L]
    [FiniteDimensional F K] [AddCommGroup M] [Module F M]
    (hcard : Fintype.card (K →ₐ[F] L) = finrank F K) (α : L →ₐ[F] Module.End F M)
    (β : K →ₐ[F] Module.End F M) (hc : ∀ a c, Commute (α a) (β c)) :
    ∃ e : (K →ₐ[F] L) → Module.End F M, (∀ x, ∑ σ, e σ x = x) ∧
      (∀ σ c x, β c (e σ x) = α (σ c) (e σ x)) ∧ (∀ σ c x, e σ (β c x) = β c (e σ x)) ∧
      (∀ σ a x, e σ (α a x) = α a (e σ x)) ∧
      ∀ N : AddSubgroup M, (∀ a, ∀ x ∈ N, α a x ∈ N) → (∀ c, ∀ x ∈ N, β c x ∈ N) →
        ∀ σ, ∀ x ∈ N, e σ x ∈ N := by sorry
