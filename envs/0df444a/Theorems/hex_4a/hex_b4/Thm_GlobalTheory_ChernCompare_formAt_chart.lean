-- Prove2me | Theorems.hex_4a.hex_b4.Thm_GlobalTheory_ChernCompare_formAt_chart
-- name    : GlobalTheory.ChernCompare.formAt_chart
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:25:58.940711+00:00
-- url     : https://prove2.me/theorems/4ab44bfe-04f0-53fd-9ab4-918436c38d24
-- title:
--   Chern Compare: form At chart
-- statement:
--   The Chern Compare construction uses the form At chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormBoundedByPositivePotential.lean#L49-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormBoundedByPositivePotential.lean#L49-L68

import Mathlib
import Definitions.hex_56.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ModelDdcForms
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_5f.hex_80.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffMulOfTsupport
import Definitions.hex_03.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormBoundedByPositivePotential
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms MeasureTheory Filter Topology
open scoped ContDiff
open GlobalTheory GlobalTheory.ChernCompare
noncomputable section
variable {e : ℕ} {X : Type} [TopologicalSpace X]

theorem GlobalTheory.ChernCompare.formAt_chart {A : FinHolAtlas e X} (P : LocPot X) (hP : IsPotential A P)
    {ψ : OpenPartialHomeomorph X (Fin e → ℂ)} (hψ : IsCompatChart A ψ) (j : Fin A.n)
    {z : Fin e → ℂ} (hz : z ∈ ψ.target) (hj : ψ.symm z ∈ (A.chart j).source) (w : Fin e → ℂ) :
    formAt ψ P z w = formAt (A.chart j) P (A.chart j (ψ.symm z))
      (fderiv ℂ (A.chart j ∘ ψ.symm) z w) := by sorry
