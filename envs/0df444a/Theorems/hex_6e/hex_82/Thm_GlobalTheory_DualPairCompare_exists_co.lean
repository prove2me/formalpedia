-- Prove2me | Theorems.hex_6e.hex_82.Thm_GlobalTheory_DualPairCompare_exists_co
-- name    : GlobalTheory.DualPairCompare.exists_co
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:04:53.295312+00:00
-- url     : https://prove2.me/theorems/6e8281bb-7a64-57e2-880f-0558b9c174af
-- title:
--   Dual Pair Compare: exists co
-- statement:
--   The Dual Pair Compare construction uses the exists co property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EmbeddingXiZeroNeZero.lean#L155-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/EmbeddingXiZeroNeZero.lean#L155-L173

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_29.hex_a1.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_WeilIdempotents
import Definitions.hex_b5.hex_08.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_StarPurelyImaginaryEqNeg
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.DualPairCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.DualPairCompare.exists_co (D : D7) : ∃ co : AE D →+ (InfinitePlace D.host.F → ℝ) × (InfinitePlace D.host.F → ℝ),
    Continuous co ∧ (∀ z, infPart D (z - GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.realPt D (co z)) = 0) ∧
      ∀ z, finPart D z = 0 → GlobalTheory.IndefiniteRowSideFullHecke.HeisenbergWeilMatrices.realPt D (co z) = z := by sorry
