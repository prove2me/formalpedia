-- Prove2me | Theorems.hex_b0.hex_79.Thm_P2M_GroundTheory_Heights__Heights_Targets_LelongPolyLimit_proof_of_compact_56c9cfadb2d6
-- name    : P2M_GroundTheory_Heights__Heights_Targets_LelongPolyLimit_proof_of_compact_56c9cfadb2d6
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T09:31:52.526577+00:00
-- url     : https://prove2.me/theorems/b0799ef0-5238-5e22-87bd-93dd0d49ca8d
-- title:
--   P2 M Ground Theory Heights  Heights Targets Lelong Poly Limit proof of compact 56c9cfadb2d6: P2 M Ground Theory Heights  Heights Targets Lelong Poly Limit proof of compact 56c9cfadb2d6
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Lelong Poly Limit proof of compact 56c9cfadb2d6 construction uses the P2 M Ground Theory Heights  Heights Targets Lelong Poly Limit proof of compact 56c9cfadb2d6 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PVarIntGraphX.lean#L32-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/ElementarySymmetric/PVarIntGraphX.lean#L32-L98

import Mathlib
import Definitions.hex_22.hex_a0.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StVarIntGraphCompact
import Definitions.hex_c8.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PVarIntGraph
import Definitions.hex_c0.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLelongPolyLimit
import Definitions.hex_5a.hex_16.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PIntegralIndep
import Definitions.hex_e5.hex_b4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_AssemblyBase
import Definitions.hex_e6.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PVarIntGraphX
import Theorems.hex_84.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_linForm_single_50b347f8c25b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial Filter Topology Matrix
open scoped ContDiff
open GroundTheory.Heights₂.Heights (varInt SmoothNear localMult linEval linForm linForm_single)
open GroundTheory.Heights₂.Heights.ComplexSets (zeroSet)

theorem P2M_GroundTheory_Heights__Heights_Targets_LelongPolyLimit_proof_of_compact_56c9cfadb2d6 (hGraph : VarIntGraphCompact.Statement) (hMult : LocalMultComap.Statement)
    (hWeight : LelongWeightLimit.Statement) : LelongPolyLimit.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«LelongPolyLimit».«proof_of_compact» := P2M_GroundTheory_Heights__Heights_Targets_LelongPolyLimit_proof_of_compact_56c9cfadb2d6
