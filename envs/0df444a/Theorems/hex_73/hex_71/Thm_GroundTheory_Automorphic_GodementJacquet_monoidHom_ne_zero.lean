-- Prove2me | Theorems.hex_73.hex_71.Thm_GroundTheory_Automorphic_GodementJacquet_monoidHom_ne_zero
-- name    : GroundTheory.Automorphic.GodementJacquet.monoidHom_ne_zero
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:36:24.55615+00:00
-- url     : https://prove2.me/theorems/7371d610-b12d-5b4e-97a6-192cccc5715b
-- title:
--   Godement Jacquet: monoid Hom ne zero
-- statement:
--   The Godement Jacquet construction uses the monoid Hom ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedParabolic.lean#L74-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedParabolic.lean#L74-L75

import Mathlib
import Definitions.hex_68.hex_1d.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedTensor
import Definitions.hex_49.hex_88.Def_GroundTheory_AutomorphicForms_InductionParabolicLocal
import Definitions.hex_26.hex_ec.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedParabolic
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
open Matrix GLnLocal Parabolic Iwasawa Measures MeasureTheory GJMatrix
open scoped NNReal ENNReal Pointwise
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (levi F n β) W}
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [MeasurableSpace F]
  [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.monoidHom_ne_zero {G : Type*} [Group G] (χ : G →* ℝ≥0) (g : G) : χ g ≠ 0 := by sorry
