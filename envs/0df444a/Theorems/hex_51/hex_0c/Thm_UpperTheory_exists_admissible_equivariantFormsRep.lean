-- Prove2me | Theorems.hex_51.hex_0c.Thm_UpperTheory_exists_admissible_equivariantFormsRep
-- name    : UpperTheory.exists_admissible_equivariantFormsRep
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:29:13.76484+00:00
-- url     : https://prove2.me/theorems/510cbc0e-72ba-5cbf-892c-40dcad82e172
-- title:
--   Upper Theory: exists admissible equivariant Forms Rep
-- statement:
--   The Upper Theory construction uses the exists admissible equivariant Forms Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsAdmissibleEquivariantFormsRep.lean#L86-L159
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ExistsAdmissibleEquivariantFormsRep.lean#L86-L159

import Mathlib
import Definitions.hex_4d.hex_9e.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsIrreducibleSubrepHeckeEigenOfInvariantForm
import Definitions.hex_6a.hex_3a.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsIsOpenIsCompactSubgroupFiniteAdelicUnitary
import Definitions.hex_58.hex_8b.Def_Development_AutomorphicArithmetic_DivisorFrames_FiniteDimensionalAutomorphicFormsUnitaryOfTypeLe
import Definitions.hex_72.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NontrivialOfNeBot
import Definitions.hex_e5.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_WeightEqOfFinitePartNeBot
import Definitions.hex_ac.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFiniteStatement
import Definitions.hex_e1.hex_ad.Def_Development_AutomorphicArithmetic_DivisorFrames_ExistsAdmissibleEquivariantFormsRep
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.UnitaryBC Formalism.UG Formalism.BasicNotions GlobalTheory.DefU

theorem UpperTheory.exists_admissible_equivariantFormsRep :
    ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (n : ℕ) (S : Type) [AddCommGroup S] [Module ℂ S] [FiniteDimensional ℂ S] (ρ : Representation ℂ (infU E n) S),
        Submodule.span ℂ (Set.range ρ) = ⊤ → ∀ (B : (UA E n → ℂ) →ₗ⋆[ℂ] (UA E n → ℂ) →ₗ[ℂ] ℂ), (∀ φ, IsAutFormU φ → φ ≠ 0 → 0 < (B φ φ).re) →
        (∀ k ∈ finU E n, ∀ φ ψ, IsAutFormU φ → IsAutFormU ψ → B (RU E n k φ) (RU E n k ψ) = B φ ψ) →
        ∀ f : S →ₗ[ℂ] (UA E n → ℂ), f ≠ 0 → (∀ v, IsAutFormU (f v)) → (∀ (x : infU E n) v, f (ρ x v) = RU E n x (f v)) →
        ∃ π : Submodule ℂ (UA E n → ℂ), IsAutRepU π ∧ ∃ f' : S →ₗ[ℂ] (UA E n → ℂ), f' ≠ 0 ∧ (∀ v, f' v ∈ π) ∧
          (∀ (x : infU E n) v, f' (ρ x v) = RU E n x (f' v)) ∧
          ∀ (κ : Type) (s : Finset κ) (y : κ → UA E n) (c : ℂ), (∀ i ∈ s, y i ∈ finU E n) →
            (∀ v, ∑ i ∈ s, RU E n (y i) (f v) = c • f v) → ∀ v, ∑ i ∈ s, RU E n (y i) (f' v) = c • f' v := by sorry
