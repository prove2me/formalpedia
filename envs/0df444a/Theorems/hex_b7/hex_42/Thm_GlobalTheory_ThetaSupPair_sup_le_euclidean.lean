-- Prove2me | Theorems.hex_b7.hex_42.Thm_GlobalTheory_ThetaSupPair_sup_le_euclidean
-- name    : GlobalTheory.ThetaSupPair.sup_le_euclidean
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:03:39.987811+00:00
-- url     : https://prove2.me/theorems/b74208aa-2e78-5713-9fc2-e9ab3eec7418
-- title:
--   Theta Sup Pair: sup le euclidean
-- statement:
--   The Theta Sup Pair construction uses the sup le euclidean property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SupLeEuclidean.lean#L49-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SupLeEuclidean.lean#L49-L110

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_5e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsLinearIndependentNormLeSuccMin
import Definitions.hex_fa.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralLeOfDisjointTranslates
import Definitions.hex_2c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsPeriodPairIdealCurveLattice
import Definitions.hex_2a.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DerivationDenominatorsAndHostFieldSizes
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_a0.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SupLeEuclidean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaSupPair
open MeasureTheory

theorem GlobalTheory.ThetaSupPair.sup_le_euclidean (ι : Type) [Fintype ι] (A : AddSubgroup (EuclideanSpace ℂ ι)) (v : ℝ)
    (hv : 1 ≤ v) (hmin : ∀ x ∈ A, x ≠ 0 → 1 / v ≤ ‖x‖ ^ 2)
    (hspan : Submodule.span ℝ (A : Set (EuclideanSpace ℂ ι)) = ⊤)
    (hdual : ∀ x, x ∈ A ↔ ∀ y ∈ A, ∃ m : ℤ, (inner ℂ y x).im = m)
    (G : EuclideanSpace ℂ ι → ℂ) (hG : Differentiable ℂ G)
    (hper : ∀ x ∈ A, ∀ z, ‖G (z + x)‖ ^ 2 * Real.exp (-Real.pi * ‖z + x‖ ^ 2) =
      ‖G z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2)) :
    (∃ Fd : Set (EuclideanSpace ℂ ι), IsAddFundamentalDomain A Fd volume) ∧
      ∀ Fd : Set (EuclideanSpace ℂ ι), IsAddFundamentalDomain A Fd volume →
      ∀ z, ‖G z‖ ^ 2 * Real.exp (-Real.pi * ‖z‖ ^ 2) ≤
        3 * (2 * (Fintype.card ι : ℝ) * v + 1) ^ Fintype.card ι *
          ⨍ w in Fd, ‖G w‖ ^ 2 * Real.exp (-Real.pi * ‖w‖ ^ 2) := by sorry
