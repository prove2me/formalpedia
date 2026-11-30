-- Prove2me | Theorems.hex_aa.hex_de.Thm_GlobalTheory_SmallBallProd_cmp_right
-- name    : GlobalTheory.SmallBallProd.cmp_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T02:01:01.32426+00:00
-- url     : https://prove2.me/theorems/aade153c-67e7-5b59-8956-adc16a96c4c3
-- title:
--   Small Ball Prod: cmp right
-- statement:
--   The Small Ball Prod construction uses the cmp right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L75-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TendstoProdSmallBallAsymptotics.lean#L75-L106

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_52.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TendstoProdSmallBallAsymptotics
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
open GlobalTheory GlobalTheory.SmallBallProd

theorem GlobalTheory.SmallBallProd.cmp_right {X Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Y']
    (ν : Measure X) (μ : Measure Y) (μ' : Measure Y') [SFinite μ] [SFinite μ']
    (σ : X → ℝ) (ρ : Y → ℝ) (ρ' : Y' → ℝ) (hσ : Measurable σ) (hρ : Measurable ρ) (hρ' : Measurable ρ')
    (σ0 : ∀ x, 0 ≤ σ x) (ρ0 : ∀ y, 0 ≤ ρ y) (a b : ENNReal) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ s, 0 ≤ s → s ≤ r → a * μ {y | Real.sqrt (ρ y) ≤ s} ≤ b * μ' {y | Real.sqrt (ρ' y) ≤ s}) :
    a * (ν.prod μ) {x | Real.sqrt (σ x.1 + ρ x.2) ≤ r}
      ≤ b * (ν.prod μ') {x | Real.sqrt (σ x.1 + ρ' x.2) ≤ r} := by sorry
