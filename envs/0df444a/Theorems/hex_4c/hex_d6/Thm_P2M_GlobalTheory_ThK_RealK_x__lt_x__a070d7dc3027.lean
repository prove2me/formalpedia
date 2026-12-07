-- Prove2me | Theorems.hex_4c.hex_d6.Thm_P2M_GlobalTheory_ThK_RealK_x__lt_x__a070d7dc3027
-- name    : P2M_GlobalTheory_ThK_RealK_x__lt_x__a070d7dc3027
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:39:34.183761+00:00
-- url     : https://prove2.me/theorems/4cd607a0-d673-5124-9cbe-4d5850aac9e0
-- title:
--   P2 M Global Theory Th K Real K x  lt x  a070d7dc3027: P2 M Global Theory Th K Real K x  lt x  a070d7dc3027
-- statement:
--   The P2 M Global Theory Th K Real K x  lt x  a070d7dc3027 construction uses the P2 M Global Theory Th K Real K x  lt x  a070d7dc3027 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenSubHwOfSurjective.lean#L346-L351
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/GenSubHwOfSurjective.lean#L346-L351

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieElementsGenerateOneParamLines
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenSubHwOfSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.RealK
open scoped TensorProduct Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions.TH GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RealLift
open GlobalTheory.RealLift.OneParam GlobalTheory.ThK.DescB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n R S : ℕ}
  {J : Matrix (Fin n) (Fin n) E}
variable (τ : ∀ w : InfinitePlace F, EmbOver E w) (w : InfinitePlace F)
variable {τ w} {C : Matrix (Fin n) (Ix R S) ℂ} {T : Submodule ℂ (UA σ J → ℂ)}
variable {a a' p q i j : ℕ} (κ : ℤ)

theorem P2M_GlobalTheory_ThK_RealK_x__lt_x__a070d7dc3027 (hκ : ((a + a' : ℕ) : ℤ) < κ) (hy : 2 * (p + q) ≤ a + a') :
    x₂ a p < x₁ a a' p q κ ∧ y₂ a p < y₁ a a' p q κ := by sorry

alias «GlobalTheory».«ThK».«RealK».«x₂_lt_x₁» := P2M_GlobalTheory_ThK_RealK_x__lt_x__a070d7dc3027
