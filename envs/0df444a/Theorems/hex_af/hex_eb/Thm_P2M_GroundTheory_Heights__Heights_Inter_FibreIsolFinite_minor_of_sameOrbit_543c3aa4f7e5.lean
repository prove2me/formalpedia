-- Prove2me | Theorems.hex_af.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_minor_of_sameOrbit_543c3aa4f7e5
-- name    : P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_minor_of_sameOrbit_543c3aa4f7e5
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:06:10.911396+00:00
-- url     : https://prove2.me/theorems/afebfe59-16df-441a-b676-1cdf35f9bd28
-- title:
--   P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite minor of same Orbit 543c3aa4f7e5: P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite minor of same Orbit 543c3aa4f7e5
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite minor of same Orbit 543c3aa4f7e5 construction uses the P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite minor of same Orbit 543c3aa4f7e5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreIsolFinite.lean#L59-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreIsolFinite.lean#L59-L63

import Mathlib
import Definitions.hex_94.hex_60.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreIsolFinite
import Definitions.hex_68.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PVanishNearPoint
import Definitions.hex_8e.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PFiniteMapOpen
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_23.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreIsolFinite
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1
open GroundTheory.Heights₂.Heights.Inter.FibreIsolFinite
variable {K : Type} {ι : K → Type} {K' : Type} {ι' : K' → Type}

theorem P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_minor_of_sameOrbit_543c3aa4f7e5 {w u : (Σ k, ι k) → ℂ} (h : SameOrbit w u) (j : ∀ k, ι k)
    (p : Σ k, ι k) : w p * u ⟨p.1, j p.1⟩ = w ⟨p.1, j p.1⟩ * u p := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«FibreIsolFinite».«minor_of_sameOrbit» := P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_minor_of_sameOrbit_543c3aa4f7e5
