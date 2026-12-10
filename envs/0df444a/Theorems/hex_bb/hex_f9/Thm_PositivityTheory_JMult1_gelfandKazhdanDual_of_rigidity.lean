-- Prove2me | Theorems.hex_bb.hex_f9.Thm_PositivityTheory_JMult1_gelfandKazhdanDual_of_rigidity
-- name    : PositivityTheory.JMult1.gelfandKazhdanDual_of_rigidity
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-09T18:46:24.343265+00:00
-- url     : https://prove2.me/theorems/bbf944e2-294c-5db3-ade8-3777ffaccb6e
-- title:
--   JMult1: gelfand Kazhdan Dual of rigidity
-- statement:
--   The JMult1 construction uses the gelfand Kazhdan Dual of rigidity property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MultiplicityOneRigidity/GelfandKazhdanDualOfRigidity.lean#L72-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MultiplicityOneRigidity/GelfandKazhdanDualOfRigidity.lean#L72-L78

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

theorem PositivityTheory.JMult1.gelfandKazhdanDual_of_rigidity (hJ : GlobalTheory.Published.JacquetShalikaRigidity)
    (hB : GlobalTheory.Published.CuspFormsBoundedGL) : GlobalTheory.Published.GelfandKazhdanDual := by sorry
