-- Prove2me | Theorems.hex_d9.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_TpIntegrandLimit_proof_3a2a73b92242
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_TpIntegrandLimit_proof_3a2a73b92242
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T15:27:27.09305+00:00
-- url     : https://prove2.me/theorems/d97f4eef-e299-5955-8cf4-48dc3555a997
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Tp Integrand Limit proof 3a2a73b92242: P2 M Ground Theory Heights  Heights Lower Bound Free Tp Integrand Limit proof 3a2a73b92242
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Tp Integrand Limit proof 3a2a73b92242 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Tp Integrand Limit proof 3a2a73b92242 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpIntegrandLimit.lean#L75-L113
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpIntegrandLimit.lean#L75-L113

import Mathlib
import Definitions.hex_38.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpIntegrandLimit
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_1f.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryPtsNull
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_60.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpIntegrandLimit
import Theorems.hex_ed.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenFibreHomog_proof_6391c2b346d6
import Theorems.hex_b9.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_FsPotLaplacian_proof_8f110261dda5
import Theorems.hex_46.hex_90.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_InvDerivDecay_proof_df326dbb8b19
import Theorems.hex_c2.hex_98.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianDecayZero_proof_0954bde49798
import Theorems.hex_28.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_LaplacianLogGrowth_proof_9994d7304fbb
import Theorems.hex_23.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ProjLineAmple_proof_144eb0aa8e30
import Theorems.hex_61.hex_05.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_VertFactorPos_proof_98f7e1cbdfbe
import Theorems.hex_6b.hex_06.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedGlue_proof_d6b5ddec5d81
import Theorems.hex_c9.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_Regular_BoundedRegularisation_proof_73a4e2c90db9
import Theorems.hex_f5.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_Regular_GlueRegularised_proof_be8bfe7e35e8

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology Set
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {Ω : Type} [Field Ω] [Algebra ℚ Ω]
  {E : Ψ → Type} [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)]
  {D : ComponentData II Ψ K ι Ω E} {O Lt : Type} [CommRing O] [AddCommGroup Lt] [Module O Lt]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_TpIntegrandLimit_proof_3a2a73b92242 (hBd : BoundaryPtsNull.Statement) :
    TpIntegrandLimit.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«TpIntegrandLimit».«proof» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_TpIntegrandLimit_proof_3a2a73b92242
