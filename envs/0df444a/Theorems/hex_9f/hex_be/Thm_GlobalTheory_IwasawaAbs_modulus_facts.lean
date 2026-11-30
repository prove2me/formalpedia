-- Prove2me | Theorems.hex_9f.hex_be.Thm_GlobalTheory_IwasawaAbs_modulus_facts
-- name    : GlobalTheory.IwasawaAbs.modulus_facts
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:10:16.118129+00:00
-- url     : https://prove2.me/theorems/9fbeee70-6e4e-55a2-9f0d-5b2377c64bb4
-- title:
--   Iwasawa Abs: modulus facts
-- statement:
--   The Iwasawa Abs construction uses the modulus facts property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaHaarIntegralFormula.lean#L13-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IwasawaHaarIntegralFormula.lean#L13-L39

import Mathlib
import Definitions.hex_b3.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarMeasureIwasawaQuotient
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositiveAveragingFunctionStatement
import Definitions.hex_b1.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaAveragingIntegralFormulaStatement
import Definitions.hex_3e.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaQuotientIntegralFormulaStatement
import Definitions.hex_2f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotientIntegralEquivariantComplexStatement
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHaarIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open scoped NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.IwasawaAbs

theorem GlobalTheory.IwasawaAbs.modulus_facts {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G] (P K : Subgroup G)
    (μP : Measure P) [μP.IsHaarMeasure] (δ : P → ℝ≥0) (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
    (hδ : ∀ p : P, μP.map (· * p) = δ p • μP) :
    (∀ p : P, δ p ≠ 0) ∧ ∀ p : P, (p : G) ∈ K → δ p = 1 := by sorry
