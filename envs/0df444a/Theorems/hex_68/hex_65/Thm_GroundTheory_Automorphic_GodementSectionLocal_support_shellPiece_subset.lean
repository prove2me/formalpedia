-- Prove2me | Theorems.hex_68.hex_65.Thm_GroundTheory_Automorphic_GodementSectionLocal_support_shellPiece_subset
-- name    : GroundTheory.Automorphic.GodementSectionLocal.support_shellPiece_subset
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-25T10:45:44.00681+00:00
-- url     : https://prove2.me/theorems/68652b1d-61fc-5c53-9caf-b7328cb9d657
-- title:
--   Godement Section Local: support shell Piece subset
-- statement:
--   The Godement Section Local construction uses the support shell Piece subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionLocal.lean#L430-L432
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GodementSectionLocal.lean#L430-L432

import Mathlib
import Definitions.hex_1e.hex_f6.Def_GroundTheory_LocalFields_LocalZeta
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_ff.hex_f0.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open scoped NNReal ValuativeRel
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSectionLocal
open GroundTheory.LocalField
noncomputable section
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]

theorem GroundTheory.Automorphic.GodementSectionLocal.support_shellPiece_subset (Φ : (Fin 2 → F) → ℂ) (m : ℤ) :
    Function.support (shellPiece Φ m) ⊆ shell F := by sorry
