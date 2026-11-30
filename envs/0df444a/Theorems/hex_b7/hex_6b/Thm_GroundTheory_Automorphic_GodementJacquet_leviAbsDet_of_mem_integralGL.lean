-- Prove2me | Theorems.hex_b7.hex_6b.Thm_GroundTheory_Automorphic_GodementJacquet_leviAbsDet_of_mem_integralGL
-- name    : GroundTheory.Automorphic.GodementJacquet.leviAbsDet_of_mem_integralGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T15:17:08.688299+00:00
-- url     : https://prove2.me/theorems/b76ba84c-5f99-530f-9805-4b65f618f40a
-- title:
--   Godement Jacquet: levi Abs Det of mem integral GL
-- statement:
--   The Godement Jacquet construction uses the levi Abs Det of mem integral GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L222-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFEInducedChar.lean#L222-L224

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

theorem GroundTheory.Automorphic.GodementJacquet.leviAbsDet_of_mem_integralGL {k : levi F n β}
    (hk : (k : GL (Fin n) F) ∈ integralGL F n) : leviAbsDet β k = 1 := by sorry
