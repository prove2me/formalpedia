-- Prove2me | Theorems.hex_73.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_of__eq_4c48d1b82b19
-- name    : P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_of__eq_4c48d1b82b19
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T08:58:26.198797+00:00
-- url     : https://prove2.me/theorems/73f2bc93-ac01-4700-b853-21657ac91e18
-- title:
--   P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data of  eq 4c48d1b82b19: P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data of  eq 4c48d1b82b19
-- statement:
--   The P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data of  eq 4c48d1b82b19 construction uses the P2 M Ground Theory Heights  Heights Lower Bound Free Pluecker Data of  eq 4c48d1b82b19 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/GenericMinors.lean#L28-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HodgeLowerBound/GenericMinors.lean#L28-L33

import Mathlib
import Definitions.hex_6d.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FlagPivot
import Definitions.hex_97.hex_25.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsPlueckerRatioTrdeg
import Definitions.hex_6e.hex_aa.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_GenericMinors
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter

theorem P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_of__eq_4c48d1b82b19 {II : IntersectionSystem} {Ψ : Type} [Fintype Ψ] [DecidableEq Ψ] {K : Type}
    [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {E : Ψ → Type}
    [∀ τ, AddCommGroup (E τ)] [∀ τ, Module Ω (E τ)] {D : ComponentData II Ψ K ι Ω E} (Pl : PlueckerData D)
    (x : Ω) : Pl.ofΩ x = algebraMap Ω (GenFrac Ω Ψ D.N) x := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LowerBoundFree».«PlueckerData».«ofΩ_eq» := P2M_GroundTheory_Heights__Heights_LowerBoundFree_PlueckerData_of__eq_4c48d1b82b19
