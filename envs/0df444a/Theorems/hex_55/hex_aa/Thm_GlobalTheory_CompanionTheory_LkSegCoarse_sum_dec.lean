-- Prove2me | Theorems.hex_55.hex_aa.Thm_GlobalTheory_CompanionTheory_LkSegCoarse_sum_dec
-- name    : GlobalTheory.CompanionTheory.LkSegCoarse.sum_dec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T07:20:08.951557+00:00
-- url     : https://prove2.me/theorems/55aa0d46-d12d-560f-ab5c-7bfb9ac0be1d
-- title:
--   Lk Seg Coarse: sum dec
-- statement:
--   The Lk Seg Coarse construction uses the sum dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/ConcatApplyEquiv.lean#L81-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SquareIntegrableSegments/SegmentSubquotients/ConcatApplyEquiv.lean#L81-L83

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_a1.hex_0e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SquareIntegrableSegments_SegmentSubquotients_ConcatApplyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LkSegCoarse
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.LkSegCoarse.sum_dec (Δ : Segment k) : ∑ a, (dec Δ a).1 = Δ.deg := by sorry
