-- Prove2me | Theorems.hex_ba.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TpCuspIntegrable_proof_c6fa169fd8ca
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_TpCuspIntegrable_proof_c6fa169fd8ca
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T15:07:16.973263+00:00
-- url     : https://prove2.me/theorems/bafdd9be-f565-4484-8dcf-b305883c4ddd
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Tp Cusp Integrable proof c6fa169fd8ca: P2 M Ground Theory Heights  Heights Lower Bound Free Tp Cusp Integrable proof c6fa169fd8ca
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Tp Cusp Integrable proof c6fa169fd8ca construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Tp Cusp Integrable proof c6fa169fd8ca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpCuspIntegrable.lean#L191-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpCuspIntegrable.lean#L191-L201

import Mathlib
import Definitions.hex_7a.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpCuspIntegrable
import Definitions.hex_ca.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelLogIntegrable
import Definitions.hex_07.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryNull
import Definitions.hex_77.hex_2e.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_GlueCharts
import Definitions.hex_c5.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpCuspIntegrable
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open ReciprocityTheory.AnForm.M (FinHolAtlas)

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_TpCuspIntegrable_proof_c6fa169fd8ca (hM : ModelLogIntegrable.Statement) (hBd : BoundaryNull.Statement) :
    TpCuspIntegrable.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«TpCuspIntegrable».«proof» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_TpCuspIntegrable_proof_c6fa169fd8ca
