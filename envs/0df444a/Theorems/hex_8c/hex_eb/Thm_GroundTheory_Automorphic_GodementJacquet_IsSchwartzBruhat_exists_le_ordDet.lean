-- Prove2me | Theorems.hex_8c.hex_eb.Thm_GroundTheory_Automorphic_GodementJacquet_IsSchwartzBruhat_exists_le_ordDet
-- name    : GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.exists_le_ordDet
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:23:57.846135+00:00
-- url     : https://prove2.me/theorems/8ceb690c-13bc-4d3c-915d-7179a7efc550
-- title:
--   Is Schwartz Bruhat: exists le ord Det
-- statement:
--   The Is Schwartz Bruhat construction uses the exists le ord Det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviConv.lean#L25-L36

import Mathlib
import Definitions.hex_9d.hex_42.Def_GroundTheory_AutomorphicForms_GL2_IsAddHaarMeasureMatrixMeasureFinSq
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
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
open Matrix GLnLocal MeasureTheory Measure
open scoped NNReal ENNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable {m : ℕ}

theorem GroundTheory.Automorphic.GodementJacquet.IsSchwartzBruhat.exists_le_ordDet {Ψ : Matrix (Fin m) (Fin m) F → ℂ}
    (hΨ : IsSchwartzBruhat Ψ) :
    ∃ A : ℕ, ∀ g : GL (Fin m) F, Ψ (g : Matrix (Fin m) (Fin m) F) ≠ 0 →
      -((A : ℤ) * m) ≤ ordDet g := by sorry
