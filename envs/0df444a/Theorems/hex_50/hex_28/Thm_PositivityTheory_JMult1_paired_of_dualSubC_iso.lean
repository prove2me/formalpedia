-- Prove2me | Theorems.hex_50.hex_28.Thm_PositivityTheory_JMult1_paired_of_dualSubC_iso
-- name    : PositivityTheory.JMult1.paired_of_dualSubC_iso
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-09T19:34:10.985905+00:00
-- url     : https://prove2.me/theorems/5028a04d-fcec-55e0-9207-941b09506c10
-- title:
--   JMult1: paired of dual Sub C iso
-- statement:
--   The JMult1 construction uses the paired of dual Sub C iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MultiplicityOneRigidity/GelfandKazhdanDualOfRigidity.lean#L14-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MultiplicityOneRigidity/GelfandKazhdanDualOfRigidity.lean#L14-L62

import Mathlib
import Definitions.hex_08.hex_bc.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_GelfandKazhdanDuality_GelfandKazhdanDualOfHyp
import Definitions.hex_45.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MultiplicityOneRigidity_GelfandKazhdanDualOfRigidity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.ContraPair GlobalTheory.DiscSpec
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC PositivityTheory.PRW.GKD
open scoped InnerProductSpace
open PositivityTheory PositivityTheory.JMult1
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem PositivityTheory.JMult1.paired_of_dualSubC_iso (hB : GlobalTheory.Published.CuspFormsBoundedGL) {π : CuspSub E a} (hπ : IsNormalised π)
    (h : (dualSubC π).Iso π) : Paired π π invTOp := by sorry
