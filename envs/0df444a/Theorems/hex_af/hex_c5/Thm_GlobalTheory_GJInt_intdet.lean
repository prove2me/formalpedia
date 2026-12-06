-- Prove2me | Theorems.hex_af.hex_c5.Thm_GlobalTheory_GJInt_intdet
-- name    : GlobalTheory.GJInt.intdet
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:54:39.9079+00:00
-- url     : https://prove2.me/theorems/afc56713-d6ba-5055-a215-4d883f3028fd
-- title:
--   GJInt: intdet
-- statement:
--   The GJInt construction uses the intdet property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralDetPowIntegerMatricesFinite.lean#L32-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LintegralDetPowIntegerMatricesFinite.lean#L32-L115

import Mathlib
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_ee.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAbsPowIntegersFiniteStatement
import Definitions.hex_55.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralAffineAbsPowBoundStatement
import Definitions.hex_4d.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralMatrixFirstRowColumnStatement
import Definitions.hex_b7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralDetPowIntegerMatricesFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit Classical
open scoped ENNReal
open GlobalTheory GlobalTheory.GJInt

theorem GlobalTheory.GJInt.intdet : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k] (μ : Measure k) [μ.IsAddHaarMeasure] (n : ℕ) (s : ℝ), -1 < s →
    ∫⁻ X : Matrix (Fin n) (Fin n) k, (intM k (Fin n) (Fin n)).indicator (fun Y => ENNReal.ofReal (if h : Y.det = 0 then 0 else nabs k (Units.mk0 Y.det h)) ^ s) X ∂(volM μ (Fin n) (Fin n)) < ⊤ := by sorry
