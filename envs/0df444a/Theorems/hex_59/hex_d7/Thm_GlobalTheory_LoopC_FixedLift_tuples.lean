-- Prove2me | Theorems.hex_59.hex_d7.Thm_GlobalTheory_LoopC_FixedLift_tuples
-- name    : GlobalTheory.LoopC.FixedLift.tuples
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T00:36:21.170071+00:00
-- url     : https://prove2.me/theorems/59d7a599-0097-5b09-8d3f-274ff15282cb
-- title:
--   Fixed Lift: tuples
-- statement:
--   The Fixed Lift construction uses the tuples property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardIntegralFramesFixedLiftLe.lean#L166-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardIntegralFramesFixedLiftLe.lean#L166-L230

import Mathlib
import Definitions.hex_70.hex_37.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowMinor
import Definitions.hex_58.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniquePlace
import Definitions.hex_3f.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StandardBaseFlagComplementIntegralLatticeStatement
import Definitions.hex_fa.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfUnimodular
import Definitions.hex_2d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CentralMapMemIntegralUnipotentFixingFrame
import Definitions.hex_c4.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PerpendicularRankIdealBoundStatement
import Definitions.hex_11.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedFramesPerpendicularVectorsStatement
import Definitions.hex_07.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesSameGramDifferBySkewSolutionStatement
import Definitions.hex_2d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MinorSmulEqRowSpaceOfCofVecOrth
import Definitions.hex_f2.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_XClassesDenom
import Definitions.hex_4b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OneLeNormMulAbsNormSq
import Definitions.hex_2d.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardIntegralFramesFixedLiftLe
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt GlobalTheory.LoopC
open scoped ENNReal Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.LoopC GlobalTheory.LoopC.FixedLift

theorem GlobalTheory.LoopC.FixedLift.tuples (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (h : V →ₗ⋆[K] V →ₗ[K] K)
    (ι : Type) [Fintype ι] (τ : ι → (K →+* ℂ)) (S0 : Submodule (𝓞 K) V) (I : Ideal (𝓞 K)) (r s : ℕ)
    (Y : Matrix (Fin r) (Fin (r + 1)) (𝓞 K)) (b₀ : Fin (r + 1)) (T : ℕ) (G : K) (M Q : ℝ)
    (hs : h.IsSymm) (hτ : ∀ v a, τ v (star a) = starRingEnd ℂ (τ v a))
    (hN : ∀ a : K, ∏ v, ‖τ v a‖ ^ 2 = |((Algebra.norm ℚ a : ℚ) : ℝ)|)
    (hpos : ∀ v, ∀ x : V, x ≠ 0 → 0 < (τ v (h x x)).re) (hι : Nonempty ι)
    (hfg : S0.FG) (hint : Formalism.HermitianLatticesTheory.IsIntegralLat h S0)
    (hrk : finrank K (Submodule.span K (S0 : Set V)) = s) (hI : I ≠ ⊥)
    (hIS : I • dualInH h S0 ≤ S0) (hd : (Y.submatrix id b₀.succAbove).det ≠ 0)
    (hdQ : (Ideal.absNorm (Ideal.span {(Y.submatrix id b₀.succAbove).det}) : ℝ) ≤ Q)
    (hIM : (Ideal.absNorm I : ℝ) ≤ M) (hM : 1 ≤ M) (hQ : 1 ≤ Q) (hT : 1 ≤ T) (hG : G ≠ 0)
    (hGQ : ∏ v, ‖τ v G‖ ≤ Q) :
    ∃ reps : Finset (Fin (r + 1) → V),
      (reps.card : ℝ) ≤ 9 ^ (s * Fintype.card ι) * (M * Q) ^ (s + s * r) ∧
      ∀ w : Fin (r + 1) → V, (∀ b, w b ∈ dualInH h S0) →
        (T : K) * h (∑ b, Formalism.HermitianLatticeCounting.LatticeSumBounds.cofVec Y b • w b) (∑ b, Formalism.HermitianLatticeCounting.LatticeSumBounds.cofVec Y b • w b) = G →
        ∃ w₀ ∈ reps, ∃ v : Fin r → V, (∀ a, v a ∈ S0) ∧ ∀ b, w b = w₀ b + ∑ a, Y a b • v a := by sorry
