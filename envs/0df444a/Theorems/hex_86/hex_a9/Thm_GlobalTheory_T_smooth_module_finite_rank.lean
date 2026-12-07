-- Prove2me | Theorems.hex_86.hex_a9.Thm_GlobalTheory_T_smooth_module_finite_rank
-- name    : GlobalTheory.T.smooth_module_finite_rank
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:02:14.495541+00:00
-- url     : https://prove2.me/theorems/86a997f4-9e8a-571e-b631-17f0f0bf28fe
-- title:
--   T: smooth module finite rank
-- statement:
--   The T construction uses the smooth module finite rank property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothModuleFiniteRankStatement.lean#L6-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothModuleFiniteRankStatement.lean#L6-L14

import Mathlib
import Definitions.hex_dd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothModuleFiniteRank
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_b3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothModuleFiniteRankStatement
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.smooth_module_finite_rank : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (A : Submodule ℂ (GAd σ J → ℂ)) (K : Set (GAd σ J)), (∀ k ∈ K, k ∈ infPts σ J) →
    (∀ ψ ∈ A, IsSm σ J ψ) → (∀ β, IsRealLine σ J β → ∀ ψ ∈ A, lineDer β ψ ∈ A) →
    (∀ k ∈ K, ∀ ψ ∈ A, (fun x => ψ (x * k)) ∈ A) → Module.rank ℂ A ≤ Cardinal.aleph0 →
    (∃ L : ℕ, ∀ (m : ℕ) (N : Fin m → Submodule ℂ (GAd σ J → ℂ)), StrictMono N → (∀ i, N i ≤ A) →
      (∀ i β, IsRealLine σ J β → ∀ ψ ∈ N i, lineDer β ψ ∈ N i) → (∀ i, ∀ k ∈ K, ∀ ψ ∈ N i, (fun x => ψ (x * k)) ∈ N i) →
      m ≤ L) →
    ∀ ψ₀ ∈ A, FiniteDimensional ℂ (Submodule.span ℂ {f | ∃ z, IsCentral σ J z ∧ f = dop z ψ₀}) := by sorry
