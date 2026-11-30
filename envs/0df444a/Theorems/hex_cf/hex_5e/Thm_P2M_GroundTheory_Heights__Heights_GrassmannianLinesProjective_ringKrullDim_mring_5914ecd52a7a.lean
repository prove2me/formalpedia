-- Prove2me | Theorems.hex_cf.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_GrassmannianLinesProjective_ringKrullDim_mring_5914ecd52a7a
-- name    : P2M_GroundTheory_Heights__Heights_GrassmannianLinesProjective_ringKrullDim_mring_5914ecd52a7a
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:03:08.749944+00:00
-- url     : https://prove2.me/theorems/cf5ee8ff-6023-44a3-a076-3b14fdda54b6
-- title:
--   P2 M Ground Theory Heights  Heights Grassmannian Lines Projective ring Krull Dim mring 5914ecd52a7a: P2 M Ground Theory Heights  Heights Grassmannian Lines Projective ring Krull Dim mring 5914ecd52a7a
-- statement:
--   The P2 M Ground Theory Heights  Heights Grassmannian Lines Projective ring Krull Dim mring 5914ecd52a7a construction uses the P2 M Ground Theory Heights  Heights Grassmannian Lines Projective ring Krull Dim mring 5914ecd52a7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PGrassLinesProj.lean#L53-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PGrassLinesProj.lean#L53-L58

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

theorem P2M_GroundTheory_Heights__Heights_GrassmannianLinesProjective_ringKrullDim_mring_5914ecd52a7a {K : Type} [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)] :
    ringKrullDim (MRing ι) = ((1 + Fintype.card (Σ k, ι k) : ℕ) : WithBot ℕ∞) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«GrassmannianLinesProjective».«ringKrullDim_mring» := P2M_GroundTheory_Heights__Heights_GrassmannianLinesProjective_ringKrullDim_mring_5914ecd52a7a
