-- Prove2me | Theorems.hex_74.hex_04.Thm_StableMatching_SMP_Rotation_eq_of_isChangedPair
-- name    : StableMatching.SMP.Rotation.eq_of_isChangedPair
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:47:00.396706+00:00
-- url     : https://prove2.me/theorems/7404b253-0632-5b5c-ac7f-70e24f0fae60
-- title:
--   A changed pair identifies its rotation
-- statement:
--   In a fixed market, suppose both $\rho$ and $\sigma$ have the same changed pair $(m,w)$ in the formal changed-pair relation, where $w$ is the partner before the change. Then
--
--   $$
--   \rho=\sigma.
--   $$
--
--   This criterion identifies rotations through a partner threshold.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/Equiv.lean#L268-L276
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.
--   Paper: Ken-ichi Kawarabayashi, Hikaru Wada, and Masataka Yoneda, A Sub-3ⁿ Upper Bound on the Number of Stable Matchings, arXiv:2611.06604v1. Theorem 2.11 (corresponding result or component), PDF page 11, https://arxiv.org/pdf/2611.06604v1#page=11

import Mathlib
import Mathlib.Order.Irreducible
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv

variable {n : ℕ} {smp : StableMatching.SMP n}



open StableMatching

open StableMatching.SMP

open StableMatching.SMP.Rotation

theorem StableMatching.SMP.Rotation.eq_of_isChangedPair {smp : SMP n}
    {ρ₁ ρ₂ : Rotation smp} (m : smp.Man) (w : smp.Woman)
    (h₁ : ρ₁.IsChangedPair m w) (h₂ : ρ₂.IsChangedPair m w) :
    ρ₁ = ρ₂ := by sorry
