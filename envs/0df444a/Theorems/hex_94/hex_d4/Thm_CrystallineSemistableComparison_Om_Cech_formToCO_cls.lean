-- Prove2me | Theorems.hex_94.hex_d4.Thm_CrystallineSemistableComparison_Om_Cech_formToCO_cls
-- name    : CrystallineSemistableComparison.Om.Cech.formToCO_cls
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:42:04.449606+00:00
-- url     : https://prove2.me/theorems/94d412ec-a3e7-544f-b41c-ef680ddc2783
-- title:
--   Cech: form To CO cls
-- statement:
--   The Cech construction uses the form To CO cls property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CechDifferentialPullback/Bridge.lean#L87-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/DifferentialFormsCech/CechDifferentialPullback/Bridge.lean#L87-L89

import Mathlib
import Definitions.hex_5d.hex_26.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_PullCochMemCoboundaries
import Definitions.hex_68.hex_43.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_GlobalDifferentialForms_FormCos
import Definitions.hex_be.hex_03.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_DifferentialFormsCech_CechDifferentialPullback_Bridge
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open CrystallineSemistableComparison CrystallineSemistableComparison.Om CrystallineSemistableComparison.Om.Cech
open GroundTheory.Arith.SchemeCoh
variable {K : Type} [Field K] {X : Scheme.{0}} (q : X ⟶ Spec (CommRingCat.of K)) {ι : Type} (U : ι → X.Opens) (a : ℕ)

theorem CrystallineSemistableComparison.Om.Cech.formToCO_cls {n : ℕ} (c : (Glob.formCos q U a).X n) (hc : (Glob.formCos q U a).cx.d n c = 0) :
    formToCO q U a n ((Glob.formCos q U a).cx.cls c hc) =
      cls (formCoch q U a n c) (by rw [← formCoch_d]; exact (congrArg _ hc).trans (map_zero _)) := by sorry
