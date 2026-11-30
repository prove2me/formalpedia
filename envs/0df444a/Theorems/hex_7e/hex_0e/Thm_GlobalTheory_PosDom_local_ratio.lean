-- Prove2me | Theorems.hex_7e.hex_0e.Thm_GlobalTheory_PosDom_local_ratio
-- name    : GlobalTheory.PosDom.local_ratio
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:51:56.580849+00:00
-- url     : https://prove2.me/theorems/7e0ef27d-7b6f-55ed-985d-3f85d940a44c
-- title:
--   Pos Dom: local ratio
-- statement:
--   The Pos Dom construction uses the local ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialMinusSmallMultiplePsh.lean#L43-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PositivePotentialMinusSmallMultiplePsh.lean#L43-L94

import Mathlib
import Definitions.hex_be.hex_1c.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialOfFun
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_ce.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositivePotentialMinusSmallMultiplePsh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PosDom
open Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M FinHolAtlas
open scoped ContDiff
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.PosDom.local_ratio (A : FinHolAtlas e X) (P Ω : LocPot X) (hP : IsPotential A P)
    (hpos : IsPosPot A P) (hΩ : IsPotential A Ω) (p : X) (j : Fin A.n)
    (hp : p ∈ (A.chart j).source) :
    ∃ r > 0, ∃ m : ℝ, Metric.closedBall (A.chart j p) r ⊆
        (A.chart j).target ∩ (A.chart j).symm ⁻¹' (P.U p ∩ Ω.U p) ∧
      ∀ y ∈ Metric.closedBall (A.chart j p) r, ∀ u : Fin e → ℂ,
        levi (Ω.φ p ∘ (A.chart j).symm) y u ≤ m * levi (P.φ p ∘ (A.chart j).symm) y u := by sorry
