-- Prove2me | Theorems.hex_b8.hex_4e.Thm_GlobalTheory_GenericUnitaryBridge_eq_of_isSpeh_one
-- name    : GlobalTheory.GenericUnitaryBridge.eq_of_isSpeh_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T22:39:10.041334+00:00
-- url     : https://prove2.me/theorems/b84ee2c6-33e6-5ddf-b02f-28a623cb700c
-- title:
--   Generic Unitary Bridge: eq of is Speh one
-- statement:
--   The Generic Unitary Bridge construction uses the eq of is Speh one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenericUnitaryDualGl.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenericUnitaryDualGl.lean#L18-L26

import Mathlib
import Definitions.hex_48.hex_3c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__SquareIntegrableSegment_bbefeb6d10c2f3c2
import Definitions.hex_b3.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__GenericUnlinkedGL_7c69bd7ad8e4964f
import Definitions.hex_84.hex_bd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsMultisegments_3817ea712472a9cc
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_08.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnitarisableSegmentTwistPrecedesAddOneLe
import Definitions.hex_cc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LanglandsClassificationUnitaryStatement
import Definitions.hex_b5.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StandardModulePropertiesStatement
import Definitions.hex_bc.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SpehLanglandsQuotientStatement
import Definitions.hex_c2.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SegmentLinkedShiftStatement
import Definitions.hex_4b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericUnitaryDualGl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel GlobalTheory.UnitaryDual GlobalTheory.GenericUnitary
open GlobalTheory GlobalTheory.GenericUnitaryBridge

theorem GlobalTheory.GenericUnitaryBridge.eq_of_isSpeh_one {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    {δ w : IrrGL k} (h : IsSpeh δ 1 w.rep) : w = δ := by sorry
