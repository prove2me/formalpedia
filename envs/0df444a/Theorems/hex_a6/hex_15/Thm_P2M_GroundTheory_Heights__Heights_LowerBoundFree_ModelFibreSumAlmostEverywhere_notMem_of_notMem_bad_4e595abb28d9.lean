-- Prove2me | Theorems.hex_a6.hex_15.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_notMem_of_notMem_bad_4e595abb28d9
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_notMem_of_notMem_bad_4e595abb28d9
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T15:09:02.774849+00:00
-- url     : https://prove2.me/theorems/a6150a98-e37c-5c7a-8f4b-96b810bb8487
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere not Mem of not Mem bad 4e595abb28d9: P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere not Mem of not Mem bad 4e595abb28d9 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Model Fibre Sum Almost Everywhere not Mem of not Mem bad 4e595abb28d9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelFibreSumAeFibres.lean#L84-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/PModelFibreSumAeFibres.lean#L84-L85

import Mathlib
import Definitions.hex_62.hex_bc.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsModelFibreSumAe
import Definitions.hex_cb.hex_ff.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeF
import Definitions.hex_4f.hex_2b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeG
import Definitions.hex_15.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PModelFibreSumAeFibres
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
open GroundTheory.Heights₂.Heights.LowerBoundFree.ModelFibreSumAlmostEverywhere
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {P : Ideal (MRing ι)} {e : ℕ}
  (M : CxModel P e) (Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ))

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_notMem_of_notMem_bad_4e595abb28d9 {E : Set M.Xc} {x : M.Xc} (hx : x ∉ modelBad M Ψ E) : x ∉ E := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«ModelFibreSumAlmostEverywhere».«notMem_of_notMem_bad» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_ModelFibreSumAlmostEverywhere_notMem_of_notMem_bad_4e595abb28d9
