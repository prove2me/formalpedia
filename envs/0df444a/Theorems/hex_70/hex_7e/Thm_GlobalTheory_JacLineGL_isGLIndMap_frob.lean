-- Prove2me | Theorems.hex_70.hex_7e.Thm_GlobalTheory_JacLineGL_isGLIndMap_frob
-- name    : GlobalTheory.JacLineGL.isGLIndMap_frob
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:34:14.98672+00:00
-- url     : https://prove2.me/theorems/707e5a01-f3aa-5c1a-bcf6-8665190d319e
-- title:
--   Jac Line GL: is GLInd Map frob
-- statement:
--   The Jac Line GL construction uses the is GLInd Map frob property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMapIntertwinerUnique.lean#L133-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetMapIntertwinerUnique.lean#L133-L150

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_8f.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsJacMapZero
import Definitions.hex_23.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedRepresentationIrreducible
import Definitions.hex_15.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharInducedJacquetStatement
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetMapIntertwinerUnique
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.KSplit GlobalTheory.RankFibre GlobalTheory.IndLineGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.JacLineGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {a b : ℕ} {α β : kˣ →* ℂˣ} {P P₁ : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup P₁] [Module ℂ P₁]
  (π : Representation ℂ (GL (Fin (a + (b + 2))) k) P) (σ : Representation ℂ (GL (Fin (a + b)) k) P₁)
  (E : P ≃ₗ[ℂ] indSp a (b + 2) α β) (E₁ : P₁ ≃ₗ[ℂ] indSp a b α β)

theorem GlobalTheory.JacLineGL.isGLIndMap_frob
    (hE : ∀ g x F, (E (π g F) : GL (Fin (a + (b + 2))) k → ℂ) x = (E F : GL (Fin (a + (b + 2))) k → ℂ) (x * g))
    (hE₁ : ∀ g x F, (E₁ (σ g F) : GL (Fin (a + b)) k → ℂ) x = (E₁ F : GL (Fin (a + b)) k → ℂ) (x * g))
    {ξ₁ ξ₂ : kˣ →* ℂˣ} {φ : indSp a (b + 2) α β →ₗ[ℂ] indSp a b α β}
    (hφ : JacLine.IsJacMap a b α β (fun x => (ξ₁ x : ℂ)) (fun x => (ξ₂ x : ℂ)) φ) :
    IsGLIndMap (part3 a b) π σ ξ₁ ξ₂ (frob π E E₁ φ) := by sorry
