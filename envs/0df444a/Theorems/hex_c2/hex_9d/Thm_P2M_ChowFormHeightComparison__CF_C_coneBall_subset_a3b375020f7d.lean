-- Prove2me | Theorems.hex_c2.hex_9d.Thm_P2M_ChowFormHeightComparison__CF_C_coneBall_subset_a3b375020f7d
-- name    : P2M_ChowFormHeightComparison__CF_C_coneBall_subset_a3b375020f7d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T13:21:29.449286+00:00
-- url     : https://prove2.me/theorems/c29dc4df-5658-5b6a-9f41-9f97c67c86f6
-- title:
--   P2 M Chow Form Height Comparison  CF C cone Ball subset a3b375020f7d: P2 M Chow Form Height Comparison  CF C cone Ball subset a3b375020f7d
-- statement:
--   The P2 M Chow Form Height Comparison  CF C cone Ball subset a3b375020f7d construction uses the P2 M Chow Form Height Comparison  CF C cone Ball subset a3b375020f7d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesOfMemSupport.lean#L23-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemMinimalPrimesOfMemSupport.lean#L23-L43

import Definitions.hex_c8.hex_2a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_Assembly
import Definitions.hex_34.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeMeetNull
import Definitions.hex_f6.hex_4c.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemMinimalPrimesOfMemSupport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPolynomial MeasureTheory GroundTheory.Heights₂.Heights
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.CF ChowFormHeightComparison₂.CF.C
variable {n : ℕ}

theorem P2M_ChowFormHeightComparison__CF_C_coneBall_subset_a3b375020f7d (h : HermNorm n) {J : Ideal (MvPolynomial (Fin n) ℂ)} (hJ : J.IsRadical) :
    coneBall h J ⊆ {0} ∪ ⋃ W ∈ (fundCycle J).support, coneBall h W := by sorry

alias «ChowFormHeightComparison₂».«CF».«C».«coneBall_subset» := P2M_ChowFormHeightComparison__CF_C_coneBall_subset_a3b375020f7d
