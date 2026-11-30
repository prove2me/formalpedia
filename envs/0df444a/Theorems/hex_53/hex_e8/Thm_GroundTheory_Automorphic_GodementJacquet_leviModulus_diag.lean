-- Prove2me | Theorems.hex_53.hex_e8.Thm_GroundTheory_Automorphic_GodementJacquet_leviModulus_diag
-- name    : GroundTheory.Automorphic.GodementJacquet.leviModulus_diag
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T15:22:16.155125+00:00
-- url     : https://prove2.me/theorems/53e84ba8-f5fa-4745-8cb7-f9a0c5c7569c
-- title:
--   Godement Jacquet: levi Modulus diag
-- statement:
--   The Godement Jacquet construction uses the levi Modulus diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L112-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L112-L130

import Mathlib
import Definitions.hex_27.hex_06.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedInv
import Definitions.hex_a7.hex_4a.Def_GroundTheory_AutomorphicForms_GL2_GJFEInducedChar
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
open Matrix GLnLocal Parabolic Measures MeasureTheory
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F] {n : ℕ} {α : Type*} [LinearOrder α] {β : Fin n → α}
omit [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementJacquet.leviModulus_diag (μ : Fin n → ℤ) :
    leviModulus β (leviDiag (F := F) β μ) =
      ∏ s : LeviIndex n β, LocalField.modulus ((uniformizer F : F) ^ μ s.1.1) := by sorry
