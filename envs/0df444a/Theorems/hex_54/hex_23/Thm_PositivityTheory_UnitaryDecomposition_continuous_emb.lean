-- Prove2me | Theorems.hex_54.hex_23.Thm_PositivityTheory_UnitaryDecomposition_continuous_emb
-- name    : PositivityTheory.UnitaryDecomposition.continuous_emb
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:31:58.085736+00:00
-- url     : https://prove2.me/theorems/542323b7-bd28-5df4-86dc-78852018bec8
-- title:
--   Unitary Decomposition: continuous emb
-- statement:
--   The Unitary Decomposition construction uses the continuous emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/ContinuousEmb.lean#L145-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/BranchingTraces/ContinuousEmb.lean#L145-L155

import Definitions.hex_0f.hex_f9.Def_Development_WeilBound_CoreStatements_BranchingTraces_HeBranching
import Definitions.hex_44.hex_14.Def_Development_WeilBound_HeckeVectors_HeckeDoubleCosets_HeckeCoefficientDegrees_DegreeHcOfGoodPresentFamily
import Definitions.hex_d5.hex_c1.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_SmoothCyclicVectors_SmoothVec
import Definitions.hex_2b.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSchur
import Definitions.hex_4c.hex_ea.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyProjectorSectionLocal
import Definitions.hex_5f.hex_f8.Def_Development_WeilBound_CoreStatements_BranchingTraces_ContinuousEmb
import Theorems.hex_b0.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_S7_GPs_continuous_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ENNReal ComplexConjugate
open PositivityTheory PositivityTheory.UnitaryDecomposition
open Formalism.REAL Formalism.MainNotions.S
variable {n : ℕ} {ε : Fin (n + 1) → Bool} {ε' : Fin n → Bool} {e : Fin n ⊕ Unit ≃ Fin (n + 1)}

theorem PositivityTheory.UnitaryDecomposition.continuous_emb : Continuous fun h : UJ ε' => emb e (um h) := by sorry
