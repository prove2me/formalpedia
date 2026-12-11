-- Prove2me | Theorems.hex_8c.hex_b7.Thm_StableMatching_SMP_stableMatching_rotationLowerSet_representation
-- name    : StableMatching.SMP.stableMatching_rotationLowerSet_representation
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:48:34.231826+00:00
-- url     : https://prove2.me/theorems/8cb72ace-f72b-5d3b-87c2-82c7e408332b
-- title:
--   Stable matchings and rotation downsets are order isomorphic
-- statement:
--   For every classical stable marriage instance, there is an order isomorphism
--
--   $$
--   e:\operatorname{StableMatching}\simeq_{\mathrm{ord}}\operatorname{LowerSet}(\operatorname{Rotation}).
--   $$
--
--   Order stable matchings by weak preference for all men, with the men-optimal one least, and order downsets by inclusion. The forward map is the existing matching-to-downset map and the inverse is the existing downset-to-matching map. **Formalization Note.** This standalone theorem presents Theorem 2.10(iii) of the paper. The paper states mutually inverse bijections. The Lean result also records the order structure. Parts (i), (ii), and (iv) concern downsets along elimination sequences, their execution from the men-optimal matching, and adding a single rotation. The Birkhoff and rotation execution bundles provide the related declarations.
-- source:
--   Underlying Lean definition for the supplemental theorem: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Birkhoff.lean#L8-L13
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Theorem 2.10(iii) (supplemental theorem from an existing definition), PDF page 11, https://arxiv.org/pdf/2611.06604v1#page=11

import Mathlib
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff

open StableMatching

theorem StableMatching.SMP.stableMatching_rotationLowerSet_representation {n : ℕ}
    (smp : StableMatching.SMP n) :
    ∃ e : smp.StableMatching ≃o LowerSet smp.Rotation,
      (∀ M, e M = M.toRotationLowerSet) ∧
      (∀ D, e.symm D = StableMatching.SMP.StableMatching.ofRotationLowerSet D) := by sorry
