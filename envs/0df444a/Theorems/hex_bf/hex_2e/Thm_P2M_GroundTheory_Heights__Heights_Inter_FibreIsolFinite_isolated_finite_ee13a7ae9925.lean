-- Prove2me | Theorems.hex_bf.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_isolated_finite_ee13a7ae9925
-- name    : P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_isolated_finite_ee13a7ae9925
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T07:04:11.96287+00:00
-- url     : https://prove2.me/theorems/bf2eab38-8904-58af-a477-ef15a70d4b04
-- title:
--   P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite isolated finite ee13a7ae9925: P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite isolated finite ee13a7ae9925
-- statement:
--   The P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite isolated finite ee13a7ae9925 construction uses the P2 M Ground Theory Heights  Heights Inter Fibre Isol Finite isolated finite ee13a7ae9925 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreIsolFinite.lean#L16-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/Intersections/PFibreIsolFinite.lean#L16-L45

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

theorem P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_isolated_finite_ee13a7ae9925 (N : ℕ) (S : Set (MvPolynomial (Fin N) ℂ)) :
    {x : Fin N → ℂ | (∀ s ∈ S, eval x s = 0) ∧
      ∀ᶠ y in 𝓝 x, (∀ s ∈ S, eval y s = 0) → y = x}.Finite := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Inter».«FibreIsolFinite».«isolated_finite» := P2M_GroundTheory_Heights__Heights_Inter_FibreIsolFinite_isolated_finite_ee13a7ae9925
