-- Prove2me | Theorems.hex_c5.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_log_hermOfFun_h_913a3bcfeff3
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_log_hermOfFun_h_913a3bcfeff3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T14:36:57.562821+00:00
-- url     : https://prove2.me/theorems/c5d6cd00-127b-59a6-9c39-437aa598976d
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free log herm Of Fun h 913a3bcfeff3: P2 M Ground Theory Heights  Heights Lower Bound Free log herm Of Fun h 913a3bcfeff3
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free log herm Of Fun h 913a3bcfeff3 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free log herm Of Fun h 913a3bcfeff3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpIntegrandLimit.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PTpIntegrandLimit.lean#L27-L34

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

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_log_hermOfFun_h_913a3bcfeff3 (a : K → ℤ) (F : ((Σ k, ι k) → ℂ) → ℝ) {z : (Σ k, ι k) → ℂ}
    (hz : ∀ k, ∃ i, z ⟨k, i⟩ ≠ 0) (hw : ∀ k, ∃ i, orbitRep z ⟨k, i⟩ ≠ 0) (hF : F (orbitRep z) ≠ 0) :
    Real.log ((hermOfFun ι a F).h z) =
      Real.log (refNorm a z) + Real.log (F (orbitRep z)) - Real.log (refNorm a (orbitRep z)) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«log_hermOfFun_h» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_log_hermOfFun_h_913a3bcfeff3
