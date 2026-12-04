-- Prove2me | Theorems.hex_52.hex_e8.Thm_PositivityTheory_ThK_SplitLoc_finsum_cells
-- name    : PositivityTheory.ThK.SplitLoc.finsum_cells
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T03:09:24.335579+00:00
-- url     : https://prove2.me/theorems/52e8a385-fcc3-55f3-a066-a26947938c71
-- title:
--   Split Loc: finsum cells
-- statement:
--   The Split Loc construction uses the finsum cells property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L191-L214
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CompactAveragingSplitting/EigenvectorLifting/ExistsUpperProjectionInverseTranspose.lean#L191-L214

import Definitions.hex_e2.hex_42.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_SplitDict
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_22.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EventuallyDeepSubset
import Definitions.hex_8e.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegrableZetaIntegrand
import Definitions.hex_70.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocallyConstantExtensionByZero
import Definitions.hex_fb.hex_17.Def_Development_WeilBound_CoreStatements_CompactAveragingSplitting_EigenvectorLifting_ExistsUpperProjectionInverseTranspose
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix Topology Filter
open scoped NNReal ENNReal Pointwise
noncomputable section
open PositivityTheory PositivityTheory.ThK PositivityTheory.ThK.SplitLoc
open GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.GLDoubling
open GlobalTheory.IwahoriInj (Deep)
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
attribute [local instance 10000] GlobalTheory.SplitWeil.matrixMeasurableSpace
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable [MeasurableSpace k] [BorelSpace k] {a : ℕ}

theorem PositivityTheory.ThK.SplitLoc.finsum_cells (μ : Measure (GL (Fin a) k)) [μ.IsHaarMeasure] {ϖ : kˣ} (hϖ : IsUnif ϖ) {f h : GL (Fin a) k → ℂ}
    (hf : Continuous f) {C : Set (GL (Fin a) k)} (hC : IsCompact C) (h0 : ∀ g, g ∉ C → h g = 0) {c : ℂ} (hc : c ≠ 0)
    (hS : ∀ S : Set (GL (Fin a) k), IsCompact S →
      (∀ x ∈ KO k (Fin a), ∀ g, (x * g ∈ S ↔ g ∈ S) ∧ (g * x ∈ S ↔ g ∈ S)) → c * ∫ g in S, f g ∂μ = ∫ g in S, h g ∂μ) :
    (Function.support fun m : {m : Fin a → ℤ // Antitone m} => ∫ g in cell k (Fin a) ϖ m.1, f g ∂μ).Finite ∧
      c * ∑ᶠ m : {m : Fin a → ℤ // Antitone m}, ∫ g in cell k (Fin a) ϖ m.1, f g ∂μ = ∫ g, h g ∂μ := by sorry
