-- Prove2me | Theorems.hex_c4.hex_4b.Thm_GlobalTheory_AutGrowth_ApproxId_bumpR_nonneg
-- name    : GlobalTheory.AutGrowth.ApproxId.bumpR_nonneg
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T02:09:28.5075+00:00
-- url     : https://prove2.me/theorems/c44bfdc3-edf7-5251-a183-aa066e37647d
-- title:
--   Approx Id: bump R nonneg
-- statement:
--   The Approx Id construction uses the bump R nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantApproxIdentityRealLieSmoothin.lean#L127-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConjInvariantApproxIdentityRealLieSmoothin.lean#L127-L127

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_7a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConjInvariantApproxIdentityRealLieSmoothin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.AutGrowth GlobalTheory.AutGrowth.ApproxId
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
omit [IsTotallyComplex E]

theorem GlobalTheory.AutGrowth.ApproxId.bumpR_nonneg (m : ℝ) (x : Lie E a) : 0 ≤ bumpR E a m x := by sorry
