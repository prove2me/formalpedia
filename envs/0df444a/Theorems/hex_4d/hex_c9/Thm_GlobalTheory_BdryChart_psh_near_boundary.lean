-- Prove2me | Theorems.hex_4d.hex_c9.Thm_GlobalTheory_BdryChart_psh_near_boundary
-- name    : GlobalTheory.BdryChart.psh_near_boundary
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:12:26.286723+00:00
-- url     : https://prove2.me/theorems/4dc95f4a-d6d0-5ecb-8e23-e2aab57aa46a
-- title:
--   Bdry Chart: psh near boundary
-- statement:
--   The Bdry Chart construction uses the psh near boundary property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySmoothBoundPotential.lean#L19-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySmoothBoundPotential.lean#L19-L147

import Mathlib
import Definitions.hex_91.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_QuasiPlurisubharmonic
import Definitions.hex_9e.hex_60.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshExt
import Definitions.hex_05.hex_53.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshMoll
import Definitions.hex_92.hex_cc.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_PshBasic
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_b5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryLocalChartExistsStatement
import Definitions.hex_a2.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChartPotentialContinuousOnStatement
import Definitions.hex_ab.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCompAnalyticStatement
import Definitions.hex_60.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPshCongrOnStatement
import Definitions.hex_23.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LimsupMaxAddTendstoStatement
import Definitions.hex_e7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothContinuousLimsupExtEqStatement
import Definitions.hex_8a.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryComplementOpenDenseStatement
import Definitions.hex_49.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySmoothBoundPotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
open GlobalTheory GlobalTheory.BdryChart

theorem GlobalTheory.BdryChart.psh_near_boundary : ∀ (D : ℕ) (Y : Type) [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] (A : ReciprocityTheory.AnForm.M.FinHolAtlas D Y) (L : ReciprocityTheory.AnForm.M.LocPot Y) (s : Y → Y → ℂ) (m : ℕ) (W : Fin m → Set Y), GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.IsBoundary A L s W → ∀ (Θ : ReciprocityTheory.AnForm.M.LocPot Y) (u : Y → ℝ) (C₁ : ℝ), ReciprocityTheory.AnForm.M.IsPotential A Θ → A.SmoothOn (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) u → GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.SumNonnegOn A Θ u (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) → (∀ y ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s, u y ≤ C₁ * Real.log (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.rad L s y)) → ∀ (x : Y) (j : Fin A.n) (z₀ : Fin D → ℂ), z₀ ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.chartPart A j (Θ.U x) → (A.chart j).symm z₀ ∉ GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s → ∃ V : Set (Fin D → ℂ), IsOpen V ∧ z₀ ∈ V ∧ (∃ M : ℝ, ∀ z ∈ V, (A.chart j).symm z ∈ GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s → u ((A.chart j).symm z) ≤ M) ∧ ∀ κ : ℝ, ReciprocityTheory.AnForm.A.IsPsh V (fun z => (max (((2 * Θ.φ x ((A.chart j).symm z) : ℝ) : EReal) + GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.limsupExt (GlobalTheory.IndefiniteRowSideFullHecke.QuasiPlurisubharmonic.opn s) u ((A.chart j).symm z)) ((-κ : ℝ) : EReal)).toReal) := by sorry
