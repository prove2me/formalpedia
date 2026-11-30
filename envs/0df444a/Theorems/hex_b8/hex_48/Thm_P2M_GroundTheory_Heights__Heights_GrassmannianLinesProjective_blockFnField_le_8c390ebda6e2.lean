-- Prove2me | Theorems.hex_b8.hex_48.Thm_P2M_GroundTheory_Heights__Heights_GrassmannianLinesProjective_blockFnField_le_8c390ebda6e2
-- name    : P2M_GroundTheory_Heights__Heights_GrassmannianLinesProjective_blockFnField_le_8c390ebda6e2
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T13:56:22.057517+00:00
-- url     : https://prove2.me/theorems/b848b075-fd3e-5952-912a-81dd05e25c67
-- title:
--   P2 M Ground Theory Heights  Heights Grassmannian Lines Projective block Fn Field le 8c390ebda6e2: P2 M Ground Theory Heights  Heights Grassmannian Lines Projective block Fn Field le 8c390ebda6e2
-- statement:
--   The P2 M Ground Theory Heights  Heights Grassmannian Lines Projective block Fn Field le 8c390ebda6e2 construction uses the P2 M Ground Theory Heights  Heights Grassmannian Lines Projective block Fn Field le 8c390ebda6e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PGrassLinesProj.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PGrassLinesProj.lean#L97-L103

import Mathlib
import Definitions.hex_32.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsGrassLinesProj
import Definitions.hex_f4.hex_c0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassArithVar
import Definitions.hex_e2.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PCoordConeArithVar
import Definitions.hex_2a.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_PIntDomainDim
import Definitions.hex_04.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PFsLineSmooth
import Definitions.hex_3b.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MixedFieldContraction_ContractMixedFieldStatement
import Definitions.hex_27.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PGrassLinesProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.GrassmannianLinesProjective

theorem P2M_GroundTheory_Heights__Heights_GrassmannianLinesProjective_blockFnField_le_8c390ebda6e2 (m : ℕ) :
    blockFnField (grassCoord 1 1 m) ≤ blockFnField (grassCoord 1 1 m ∘ coordMap m) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«GrassmannianLinesProjective».«blockFnField_le» := P2M_GroundTheory_Heights__Heights_GrassmannianLinesProjective_blockFnField_le_8c390ebda6e2
