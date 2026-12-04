-- Prove2me | Theorems.hex_9f.hex_c6.Thm_GlobalTheory_LevelType_exists_canon_lift
-- name    : GlobalTheory.LevelType.exists_canon_lift
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:38:13.09776+00:00
-- url     : https://prove2.me/theorems/9fc6328c-cbca-58af-9f89-f66374f1e8ea
-- title:
--   Level Type: exists canon lift
-- statement:
--   The Level Type construction uses the exists canon lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsLiftOfMemKO.lean#L205-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsIsLiftOfMemKO.lean#L205-L218

import Mathlib
import Definitions.hex_0d.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTypeGroupBlockLift
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_30.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContractNeZero
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelType
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.StepData GlobalTheory.SmGL.DepthZero ValuativeRel Matrix
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] {p : ℕ}
  {n : Type} [Fintype n] [DecidableEq n]
variable [Fact p.Prime]

theorem GlobalTheory.LevelType.exists_canon_lift (hp : resCard F = p) (g : GL n (ZMod p)) :
    ∃ h : GL n F, (∀ a b, h.val a b = ((g.val a b).val : F)) ∧ IsLift g h := by sorry
