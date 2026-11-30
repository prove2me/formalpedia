-- Prove2me | Theorems.hex_ba.hex_53.Thm_GroundTheory_Automorphic_GodementJacquet_leviIdx_bijective
-- name    : GroundTheory.Automorphic.GodementJacquet.leviIdx_bijective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:58:19.610111+00:00
-- url     : https://prove2.me/theorems/ba53b328-db40-5909-9d6e-4d543f42b502
-- title:
--   Godement Jacquet: levi Idx bijective
-- statement:
--   The Godement Jacquet construction uses the levi Idx bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELevi.lean#L189-L208
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELevi.lean#L189-L208

import Mathlib
import Definitions.hex_86.hex_1a.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviMulti
import Definitions.hex_b8.hex_72.Def_GroundTheory_AutomorphicForms_InductionParabolic
import Definitions.hex_cc.hex_d3.Def_GroundTheory_AutomorphicForms_GL2_GJFELevi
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
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}

theorem GroundTheory.Automorphic.GodementJacquet.leviIdx_bijective :
    Function.Bijective fun p : (Σ a : Set.range β, Fin (blockSize β a) × Fin (blockSize β a)) =>
      leviIdx β p.1 p.2.1 p.2.2 := by sorry
