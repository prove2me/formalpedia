-- Prove2me | Theorems.hex_cb.hex_77.Thm_CompanionTheory_PfEss_Zc2_cs_orderfree
-- name    : CompanionTheory.PfEss.Zc2.cs_orderfree
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:16:13.654576+00:00
-- url     : https://prove2.me/theorems/cb77bba7-f900-56b8-99f1-7f257e350c6c
-- title:
--   Zc2: cs orderfree
-- statement:
--   The Zc2 construction uses the cs orderfree property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/SquareIntegrableSegments/SegmentReordering/CsOrderfree.lean#L38-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/ProductFormulaTheory/SquareIntegrableSegments/SegmentReordering/CsOrderfree.lean#L38-L56

import Mathlib
import Definitions.hex_48.hex_f7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_ZelevinskyCosocles_GKLocal
import Definitions.hex_a5.hex_a0.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ZelevinskyClassification_PropsCos
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_d6.hex_3a.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_SquareIntegrableSegments_SegmentReordering_CsReorderord
import Definitions.hex_98.hex_80.Def_CompanionTheory_AutomorphicTheory_ProductFormulaTheory_SquareIntegrableSegments_SegmentReordering_CsOrderfree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Cos
open CompanionTheory CompanionTheory.PfEss CompanionTheory.PfEss.Zc2

theorem CompanionTheory.PfEss.Zc2.cs_orderfree : ∀ {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → LUnlinkedComm k → LOrderFree k := by sorry
