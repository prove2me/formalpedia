-- Prove2me | Theorems.hex_88.hex_cd.Thm_GlobalTheory_PoincareLevi_rFun_chart
-- name    : GlobalTheory.PoincareLevi.rFun_chart
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T10:52:12.814594+00:00
-- url     : https://prove2.me/theorems/88cd2a61-1151-48b0-a927-1ea351362703
-- title:
--   Poincare Levi: r Fun chart
-- statement:
--   The Poincare Levi construction uses the r Fun chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialPsh.lean#L15-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryPotentialPsh.lean#L15-L65

import Mathlib
import Definitions.hex_ba.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AnalyticLogResolution
import Definitions.hex_43.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffAtOfIsPotential
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_d1.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviFormLogPotentialFormula
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
import Definitions.hex_38.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialPsh
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions GlobalTheory.LogResInt Filter Topology
open scoped ENNReal ContDiff
open GlobalTheory GlobalTheory.PoincareLevi
noncomputable section

theorem GlobalTheory.PoincareLevi.rFun_chart {d : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas d X} {L : LocPot X}
    {s : X → X → ℂ} (hL : IsPotential A L) (hs : IsSection A L s) (j : Fin A.n)
    {y : Fin d → ℂ} (hy : y ∈ (A.chart j).target)
    (hb : s ((A.chart j).symm y) ((A.chart j).symm y) ≠ 0) (w : Fin d → ℂ) :
    ContDiffAt ℝ 2 (rFun L s ∘ (A.chart j).symm) y ∧
      levi (rFun L s ∘ (A.chart j).symm) y w =
        2 * levi (L.φ ((A.chart j).symm y) ∘ (A.chart j).symm) y w := by sorry
