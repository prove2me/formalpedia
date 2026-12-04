-- Prove2me | Theorems.hex_89.hex_b9.Thm_GlobalTheory_PointLawsEdge_real_pos_of_int_ge
-- name    : GlobalTheory.PointLawsEdge.real_pos_of_int_ge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T08:00:47.894228+00:00
-- url     : https://prove2.me/theorems/89b9ee00-993e-5e77-bf83-08192ea1ded9
-- title:
--   Point Laws Edge: real pos of int ge
-- statement:
--   The Point Laws Edge construction uses the real pos of int ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/SubsingletonOfLeOne.lean#L18-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/LevelGroupExamples/SubsingletonOfLeOne.lean#L18-L99

import Mathlib
import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAddRight
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_b4.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_BetaAtAddLeftAndDiagEqTwoOrder
import Definitions.hex_13.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsGoodIntegral
import Definitions.hex_80.hex_80.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsProperOfSubsingleton
import Definitions.hex_01.hex_20.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_BetaAtClosedPoint
import Definitions.hex_63.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PeriodFormAdditiveBalancedPosDefBoundedRank
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_SubsingletonOfLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PointLawsEdge
open Filter Topology Matrix

theorem GlobalTheory.PointLawsEdge.real_pos_of_int_ge {ι : Type} [Fintype ι] (M : ι → ι → ℝ) (hs : ∀ i k, M i k = M k i) {c : ℝ} (hc : 0 < c)
    (hM : ∀ z : ι → ℤ, z ≠ 0 → c ≤ ∑ i, ∑ k, (z i : ℝ) * z k * M i k) (x : ι → ℝ) (hx : x ≠ 0) :
    0 < ∑ i, ∑ k, x i * x k * M i k := by sorry
