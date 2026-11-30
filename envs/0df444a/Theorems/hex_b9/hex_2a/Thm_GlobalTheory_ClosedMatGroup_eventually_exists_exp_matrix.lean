-- Prove2me | Theorems.hex_b9.hex_2a.Thm_GlobalTheory_ClosedMatGroup_eventually_exists_exp_matrix
-- name    : GlobalTheory.ClosedMatGroup.eventually_exists_exp_matrix
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:48:07.122632+00:00
-- url     : https://prove2.me/theorems/b92a1a6b-63a7-5c48-bd51-eeaa31b03841
-- title:
--   Closed Mat Group: eventually exists exp matrix
-- statement:
--   The Closed Mat Group construction uses the eventually exists exp matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClosedMatrixSubgroupTheorem.lean#L166-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ClosedMatrixSubgroupTheorem.lean#L166-L176

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.ClosedMatGroup

theorem GlobalTheory.ClosedMatGroup.eventually_exists_exp_matrix {m : ℕ} {S : Set (Matrix (Fin m) (Fin m) ℂ)} (hS : PI.IsMatGroup S)
    {U : Set (Matrix (Fin m) (Fin m) ℂ)} (hU : U ∈ 𝓝 (0 : Matrix (Fin m) (Fin m) ℂ)) :
    ∀ᶠ g in 𝓝 (1 : Matrix (Fin m) (Fin m) ℂ), g ∈ S → ∃ X ∈ U, X ∈ lieOf S ∧ NormedSpace.exp X = g := by sorry
