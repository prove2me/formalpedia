-- Prove2me | Theorems.hex_4a.hex_38.Thm_GroundTheory_Automorphic_GodementJacquet_prod_splitSymm
-- name    : GroundTheory.Automorphic.GodementJacquet.prod_splitSymm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:49:52.506982+00:00
-- url     : https://prove2.me/theorems/4a387ccb-68b5-5d79-8f71-4fbf7763bf6a
-- title:
--   Godement Jacquet: prod split Symm
-- statement:
--   The Godement Jacquet construction uses the prod split Symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviMulti.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviMulti.lean#L48-L54

import Mathlib
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel
import Definitions.hex_86.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviMulti
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open Matrix GLnLocal MeasureTheory Measure Parabolic
open scoped NNReal ENNReal
set_option linter.unusedSectionVars false
universe uF u w
variable {F : Type uF} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ι → ℕ} {a : ι}

theorem GroundTheory.Automorphic.GodementJacquet.prod_splitSymm {M : Type*} [CommMonoid M] (f : ∀ i, GL (Fin (d i)) F → M)
    (g : GL (Fin (d a)) F) (y : ∀ i : {i // i ≠ a}, GL (Fin (d i)) F) :
    ∏ i, f i (splitSymm d a g y i) = f a g * ∏ j : {i // i ≠ a}, f j (y j) := by sorry
