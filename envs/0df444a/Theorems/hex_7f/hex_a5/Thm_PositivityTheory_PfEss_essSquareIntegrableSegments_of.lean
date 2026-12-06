-- Prove2me | Theorems.hex_7f.hex_a5.Thm_PositivityTheory_PfEss_essSquareIntegrableSegments_of
-- name    : PositivityTheory.PfEss.essSquareIntegrableSegments_of
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:26:24.653592+00:00
-- url     : https://prove2.me/theorems/7fa5bf60-eb34-52ca-9e5a-e2e6dd2f7da7
-- title:
--   Pf Ess: ess Square Integrable Segments of
-- statement:
--   The Pf Ess construction uses the ess Square Integrable Segments of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/Development.lean#L28-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/Development.lean#L28-L34

import Mathlib
import Definitions.hex_07.hex_6d.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_TempProdUsedOf
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_db.hex_be.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentOfTwistedSquareIntegrable
import Definitions.hex_31.hex_df.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_ExistsUnitaryCentralTwist
import Definitions.hex_70.hex_84.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_Development
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL
open PositivityTheory PositivityTheory.PfEss

theorem PositivityTheory.PfEss.essSquareIntegrableSegments_of (hE : GlobalTheory.Published.LanglandsExhaustionGL)
    (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (hF : GlobalTheory.Published.StandardFunctorsFiniteLength)
    (hS : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k], Zc.LSocleGL k)
    (hL : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k], Zc.LSegExists k)
    (hJ : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [CharZero k], Zc.LSegJacquet k) : GlobalTheory.Published.EssSquareIntegrableSegments := by sorry
