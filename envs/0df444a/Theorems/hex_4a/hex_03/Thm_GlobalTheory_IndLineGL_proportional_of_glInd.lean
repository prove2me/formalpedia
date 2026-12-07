-- Prove2me | Theorems.hex_4a.hex_03.Thm_GlobalTheory_IndLineGL_proportional_of_glInd
-- name    : GlobalTheory.IndLineGL.proportional_of_glInd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:48:27.658601+00:00
-- url     : https://prove2.me/theorems/4a036b1e-9530-5d10-a7ff-8e20de21e97f
-- title:
--   Ind Line GL: proportional of gl Ind
-- statement:
--   The Ind Line GL construction uses the proportional of gl Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCharInducedJacquet.lean#L27-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryCharInducedJacquet.lean#L27-L72

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocFieldFv
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_ca.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSmoothDetPair
import Definitions.hex_31.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetHomLeviTgtBoundStatement
import Definitions.hex_f8.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetHomEquivTransferStatement
import Definitions.hex_13.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiltrationCentralCharDistinctStatement
import Definitions.hex_cb.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorTorusCharacterStatement
import Definitions.hex_07.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellCharacterDistinctStatement
import Definitions.hex_3a.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellIrreducibleSubquotientStatement
import Definitions.hex_0f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellMiddleIrreducibleStatement
import Definitions.hex_51.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIrreducibleAlt
import Definitions.hex_c5.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryCharInducedJacquet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.IndLineGL
open scoped GlobalTheory.IndLineGL
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndLineGL

theorem GlobalTheory.IndLineGL.proportional_of_glInd : GlobalTheory.ThK.KP → ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a a' m : ℕ), m + 2 = a + a' → a' < a → ∀ (α₀ β₀ : kˣ →* ℂˣ), IsSmoothChar α₀ → IsSmoothChar β₀ →
    (∀ x, ‖((α₀ x : ℂˣ) : ℂ)‖ = 1) → (∀ x, ‖((β₀ x : ℂˣ) : ℂ)‖ = 1) →
    ∀ (P P₁ : Type) [AddCommGroup P] [Module ℂ P] [AddCommGroup P₁] [Module ℂ P₁]
      (π : Representation ℂ (GL (Fin (a + a')) k) P) (σ₁ : Representation ℂ (GL (Fin m) k) P₁),
      IsSmooth π → Nonempty (π.Equiv (prod₂ (detRep (Fin a) α₀) (detRep (Fin a') β₀))) → σ₁.IsIrreducible →
      ∀ (e : (Σ i : Fin 3, Fin (blk3 m i)) ≃ Fin (a + a')) (ξ₁ ξ₂ : kˣ →* ℂˣ)
        (A A' : P →ₗ[ℂ] (GL (Fin (a + a')) k → P₁)),
        IsGLIndMap e π σ₁ ξ₁ ξ₂ A → IsGLIndMap e π σ₁ ξ₁ ξ₂ A' → A = 0 ∨ ∃ c : ℂ, A' = c • A := by sorry
