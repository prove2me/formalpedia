-- Prove2me | Theorems.hex_c1.hex_03.Thm_GlobalTheory_BdExtend_levi_zero_compat
-- name    : GlobalTheory.BdExtend.levi_zero_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:29:16.789289+00:00
-- url     : https://prove2.me/theorems/c1033812-adea-51e7-88e5-f5193ae55145
-- title:
--   Bd Extend: levi zero compat
-- statement:
--   The Bd Extend construction uses the levi zero compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedPluriharmonicExtendsSmoothly.lean#L62-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundedPluriharmonicExtendsSmoothly.lean#L62-L97

import Mathlib
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Definitions.hex_e6.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PluriharmonicLogSingularExtendStatement
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_28.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPluriharmonicExtendsSmoothly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Set Metric MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.Mean4O
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.BdExtend
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}

theorem GlobalTheory.BdExtend.levi_zero_compat {Z : Set X} (hZ : IsClosed Z) {Θ : LocPot X} {u : X → ℝ} (hΘ : IsPotential A Θ)
    (hu : A.SmoothOn Zᶜ u)
    (hL : ∀ j, ∀ y ∈ (A.chart j).target, (A.chart j).symm y ∉ Z → ∀ w, leviAt A (Θ + LocPot.ofFun u) j y w = 0)
    {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hψ : IsCompatChart A ψ) (x : X) {z : Fin e → ℂ}
    (hz : z ∈ ψ.target) (hx : ψ.symm z ∈ Θ.U x) (hzZ : ψ.symm z ∉ Z) (w : Fin e → ℂ) :
    levi ((fun y => Θ.φ x y + u y) ∘ ψ.symm) z w = 0 := by sorry
