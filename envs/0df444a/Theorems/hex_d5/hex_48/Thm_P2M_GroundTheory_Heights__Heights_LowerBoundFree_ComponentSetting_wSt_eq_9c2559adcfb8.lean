-- Prove2me | Theorems.hex_d5.hex_48.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_wSt_eq_9c2559adcfb8
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_wSt_eq_9c2559adcfb8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:37:43.682054+00:00
-- url     : https://prove2.me/theorems/d5482ebc-5ff3-5c6a-a808-1a8ba19bae70
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting w St eq 9c2559adcfb8: P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting w St eq 9c2559adcfb8
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting w St eq 9c2559adcfb8 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Component Setting w St eq 9c2559adcfb8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpIntegrandLimit.lean#L38-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpIntegrandLimit.lean#L38-L73

import Mathlib
import Definitions.hex_38.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsTpIntegrandLimit
import Definitions.hex_10.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PVertFactorPos
import Definitions.hex_1f.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsBoundaryPtsNull
import Definitions.hex_d9.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_RegWeightLimits
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_60.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PTpIntegrandLimit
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
omit [DecidableEq Ψ]

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_wSt_eq_9c2559adcfb8 (X : ComponentSetting D O Lt) (B p q : ℕ) (hq : 1 ≤ q)
    (t t' : ℝ) {z : (Σ k, ι k) → ℂ} (hz : z ∈ mcPts (mCoordIdeal D.y)) :
    X.wSt B p q t t' z = (Real.log (X.S'.ref.h z) - Real.log (X.S.ref.h z)) +
      X.S'.bregWeight t' (X.M.proj z) - X.S.regWeight t (X.M.proj z) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ComponentSetting».«wSt_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ComponentSetting_wSt_eq_9c2559adcfb8
