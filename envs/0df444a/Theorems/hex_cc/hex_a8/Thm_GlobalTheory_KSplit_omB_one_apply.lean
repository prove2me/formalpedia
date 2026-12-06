-- Prove2me | Theorems.hex_cc.hex_a8.Thm_GlobalTheory_KSplit_omB_one_apply
-- name    : GlobalTheory.KSplit.omB_one_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T20:06:56.480994+00:00
-- url     : https://prove2.me/theorems/cca8e1f2-2395-504b-9b95-8c72d537b2c1
-- title:
--   KSplit: om B one apply
-- statement:
--   The KSplit construction uses the om B one apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwiningMapIntoInducedRight.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwiningMapIntoInducedRight.lean#L19-L22

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedRight
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix Filter Topology
open GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
open GlobalTheory GlobalTheory.KSplit
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.KSplit.omB_one_apply {A' D : Type} [Fintype A'] [DecidableEq A'] [Fintype D] [DecidableEq D]
    (ν α : kˣ →* ℂˣ) (x : GL D k) (Ψ : Matrix A' D k → ℂ) (Y : Matrix A' D k) :
    omB ν α 1 x Ψ Y = (α (gdet x) : ℂ) * apow (gdet x) ((Fintype.card A' : ℂ) / 2) * Ψ (Y * x.val) := by sorry
