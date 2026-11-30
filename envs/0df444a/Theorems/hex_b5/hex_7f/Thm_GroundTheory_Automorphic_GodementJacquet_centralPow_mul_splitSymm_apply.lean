-- Prove2me | Theorems.hex_b5.hex_7f.Thm_GroundTheory_Automorphic_GodementJacquet_centralPow_mul_splitSymm_apply
-- name    : GroundTheory.Automorphic.GodementJacquet.centralPow_mul_splitSymm_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:53:00.328521+00:00
-- url     : https://prove2.me/theorems/b57fe3ab-4e6c-44d8-a058-7be050edbf46
-- title:
--   Godement Jacquet: central Pow mul split Symm apply
-- statement:
--   The Godement Jacquet construction uses the central Pow mul split Symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviMulti.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviMulti.lean#L56-L60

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

theorem GroundTheory.Automorphic.GodementJacquet.centralPow_mul_splitSymm_apply (j : ι → ℤ) (y : ∀ i : {i // i ≠ a}, GL (Fin (d i)) F)
    (k : {i // i ≠ a}) :
    ((fun i => centralUnif F (d i) ^ j i) * splitSymm d a 1 y) k =
      centralUnif F (d k) ^ j k * y k := by sorry
