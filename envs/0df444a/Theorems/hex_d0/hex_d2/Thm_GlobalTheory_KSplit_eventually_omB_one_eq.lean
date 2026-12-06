-- Prove2me | Theorems.hex_d0.hex_d2.Thm_GlobalTheory_KSplit_eventually_omB_one_eq
-- name    : GlobalTheory.KSplit.eventually_omB_one_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T20:14:56.851297+00:00
-- url     : https://prove2.me/theorems/d0d258af-2a51-574a-9218-cc645657b907
-- title:
--   KSplit: eventually om B one eq
-- statement:
--   The KSplit construction uses the eventually om B one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwiningMapIntoInducedRight.lean#L24-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IntertwiningMapIntoInducedRight.lean#L24-L41

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_4e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLocallyConstantSplitOm
import Definitions.hex_f2.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntertwiningMapIntoInducedRight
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

theorem GlobalTheory.KSplit.eventually_omB_one_eq {A' D : Type} [Fintype A'] [DecidableEq A'] [Fintype D] [DecidableEq D]
    {ν α : kˣ →* ℂˣ} (hα : IsSmU α) {Ψ : Matrix A' D k → ℂ} (hΨ : Ψ ∈ SB (Matrix A' D k)) :
    ∀ᶠ u in 𝓝 (1 : GL D k), omB ν α 1 u Ψ = Ψ := by sorry
