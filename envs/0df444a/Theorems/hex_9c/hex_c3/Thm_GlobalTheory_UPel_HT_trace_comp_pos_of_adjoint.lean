-- Prove2me | Theorems.hex_9c.hex_c3.Thm_GlobalTheory_UPel_HT_trace_comp_pos_of_adjoint
-- name    : GlobalTheory.UPel.HT.trace_comp_pos_of_adjoint
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:03:58.285928+00:00
-- url     : https://prove2.me/theorems/9cc34656-06d1-58a4-84f0-06afaa0c568d
-- title:
--   HT: trace comp pos of adjoint
-- statement:
--   The HT construction uses the trace comp pos of adjoint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceCompPosOfAdjoint.lean#L10-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceCompPosOfAdjoint.lean#L10-L44

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_88.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLatticeStatement
import Definitions.hex_75.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCompPosOfAdjoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped TensorProduct InnerProductSpace
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT

theorem GlobalTheory.UPel.HT.trace_comp_pos_of_adjoint {V : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (g : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hs : ∀ u v, g u v = g v u) (hp : ∀ u, u ≠ 0 → 0 < g u u)
    (T T' : V →ₗ[ℝ] V) (hadj : ∀ u v, g (T u) v = g u (T' v)) (hT' : T' ≠ 0) :
    0 < LinearMap.trace ℝ V (T ∘ₗ T') := by sorry
