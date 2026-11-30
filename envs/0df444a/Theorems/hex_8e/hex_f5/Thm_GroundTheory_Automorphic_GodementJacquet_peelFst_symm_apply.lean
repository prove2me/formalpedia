-- Prove2me | Theorems.hex_8e.hex_f5.Thm_GroundTheory_Automorphic_GodementJacquet_peelFst_symm_apply
-- name    : GroundTheory.Automorphic.GodementJacquet.peelFst_symm_apply
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T16:45:33.566329+00:00
-- url     : https://prove2.me/theorems/8ef50b46-7cfc-48cf-8136-9510761584c5
-- title:
--   Godement Jacquet: peel Fst symm apply
-- statement:
--   The Godement Jacquet construction uses the peel Fst symm apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L215-L224
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJFELeviPeel.lean#L215-L224

import Mathlib
import Definitions.hex_27.hex_04.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviConv
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Definitions.hex_15.hex_24.Def_GroundTheory_AutomorphicForms_LeviStagesProduct
import Definitions.hex_ce.hex_27.Def_GroundTheory_AutomorphicForms_GL2_GJFELeviPeel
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
set_option linter.unusedSectionVars false
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℕ) (H : Type*) [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] (a : ι)

theorem GroundTheory.Automorphic.GodementJacquet.peelFst_symm_apply (q : GL (Fin (d a)) F × ((∀ i : {i // i ≠ a}, GL (Fin (d i)) F) × H)) :
    (peelFst d H a).symm q = (splitSymm d a q.1 q.2.1, q.2.2) := by sorry
