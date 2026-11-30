-- Prove2me | Theorems.hex_90.hex_61.Thm_GroundTheory_Automorphic_GodementJacquet_splitSymm_one_mulSingle
-- name    : GroundTheory.Automorphic.GodementJacquet.splitSymm_one_mulSingle
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T16:49:53.752133+00:00
-- url     : https://prove2.me/theorems/9061b019-0f7e-5350-8cfc-d6902ca3278a
-- title:
--   Godement Jacquet: split Symm one mul Single
-- statement:
--   The Godement Jacquet construction uses the split Symm one mul Single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviMulti.lean#L33-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviMulti.lean#L33-L46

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

theorem GroundTheory.Automorphic.GodementJacquet.splitSymm_one_mulSingle (j : {i // i ≠ a}) (c : GL (Fin (d j)) F) :
    splitSymm d a 1 (Pi.mulSingle j c) = (Pi.mulSingle (j : ι) c : ∀ i, GL (Fin (d i)) F) := by sorry
