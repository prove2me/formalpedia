-- Prove2me | Theorems.hex_8c.hex_79.Thm_StableMatching_SMP_Rotation_ExposedRotation_toRotation_eq_iff
-- name    : StableMatching.SMP.Rotation.ExposedRotation.toRotation_eq_iff
-- status  : Proved
-- author  : @Hikaru Wada
-- created : 2026-12-11T08:46:47.681522+00:00
-- url     : https://prove2.me/theorems/8c792016-0997-50a1-b336-744b8ff023b9
-- title:
--   When two exposed cycles represent the same rotation
-- statement:
--   For two exposed rotations $\rho_1,\rho_2$ of the same market,
--
--   $$
--   \operatorname{toRotation}(\rho_1)=\operatorname{toRotation}(\rho_2)
--   \iff \rho_1\text{ and }\rho_2\text{ are equivalent}.
--   $$
--
--   Here equivalence is the library's relation on exposed rotation representatives.
-- source:
--   Lean source: https://github.com/constantpi/StableMatchingLean/blob/4e554dbd399e8e8c4cdc63457a33e565ee0af87e/StableMatching/Rotation/DefEquality.lean#L66-L70
--   Lean code attribution: Hikaru Wada (software author), Apache-2.0.

import Mathlib
import Mathlib.GroupTheory.Perm.Cycle.Basic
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
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed

variable {n : ℕ} {smp : StableMatching.SMP n}



open StableMatching

open StableMatching.SMP

open StableMatching.SMP.Rotation

open StableMatching.SMP.Rotation.ExposedRotation

theorem StableMatching.SMP.Rotation.ExposedRotation.toRotation_eq_iff
    (ρ₁ ρ₂ : ExposedRotation smp) :
    ρ₁.toRotation = ρ₂.toRotation ↔ ρ₁.Equivalent ρ₂ := by sorry
