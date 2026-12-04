-- Prove2me | Theorems.hex_88.hex_32.Thm_GlobalTheory_GJReg_differentiable_chiS
-- name    : GlobalTheory.GJReg.differentiable_chiS
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T17:20:32.649752+00:00
-- url     : https://prove2.me/theorems/88329624-7b04-5f18-882c-83d90983faee
-- title:
--   GJReg: differentiable chi S
-- statement:
--   The GJReg construction uses the differentiable chi S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaIdentityAnalyticContinuation.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZetaIdentityAnalyticContinuation.lean#L11-L19

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_83.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulRightMemSB
import Definitions.hex_a5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZetaIdentityAnalyticContinuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit GlobalTheory.GJReg
noncomputable section
open GlobalTheory GlobalTheory.GJReg

theorem GlobalTheory.GJReg.differentiable_chiS {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] {n : ℕ} (ν : kˣ →* ℂˣ) (g : GL (Fin n) k) :
    Differentiable ℂ fun s : ℂ => chiS ν s g := by sorry
