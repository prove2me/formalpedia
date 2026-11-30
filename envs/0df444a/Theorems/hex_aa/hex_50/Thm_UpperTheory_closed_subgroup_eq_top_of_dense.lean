-- Prove2me | Theorems.hex_aa.hex_50.Thm_UpperTheory_closed_subgroup_eq_top_of_dense
-- name    : UpperTheory.closed_subgroup_eq_top_of_dense
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T00:27:15.278809+00:00
-- url     : https://prove2.me/theorems/aa509bec-b7ca-432a-ab54-0928831ae825
-- title:
--   Upper Theory: closed subgroup eq top of dense
-- statement:
--   The Upper Theory construction uses the closed subgroup eq top of dense property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ClosedSubgroupEqTopOfDense.lean#L48-L80
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/ClosedSubgroupEqTopOfDense.lean#L48-L80

import Mathlib
import Definitions.hex_ee.hex_c1.Def_Development_AutomorphicArithmetic_DivisorFrames_ClosedSubgroupEqTopOfDense
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology

theorem UpperTheory.closed_subgroup_eq_top_of_dense :
    ∀ (G : Type) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] (M : Subgroup G), IsClosed (M : Set G) →
        (∀ μ : G →* Circle, Continuous μ → (∀ m ∈ M, μ m = 1) → μ = 1) →
        (∀ W ∈ nhds (1 : G), ∃ O : OpenSubgroup G, ∀ o ∈ O, ∃ m ∈ M, ∃ w ∈ W, o = m * w) → M = ⊤ := by sorry
