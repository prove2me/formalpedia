-- Prove2me | Theorems.hex_54.hex_2e.Thm_GlobalTheory_QuotStage_quotStages
-- name    : GlobalTheory.QuotStage.quotStages
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:13:58.496399+00:00
-- url     : https://prove2.me/theorems/542e75d9-5e97-5478-9a68-50bc57e77ad2
-- title:
--   Quot Stage: quot Stages
-- statement:
--   The Quot Stage construction uses the quot Stages property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotStages.lean#L29-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuotStages.lean#L29-L67

import Mathlib
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqOfNonneg
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_25.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuotStages
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.CurveDens GlobalTheory.Cartier
open scoped ComplexOrder
open GlobalTheory GlobalTheory.QuotStage
open Matrix

theorem GlobalTheory.QuotStage.quotStages : ∀ (m l n : Type) [Fintype m] [Fintype l] [Fintype n] [DecidableEq m] [DecidableEq l] [DecidableEq n], (∀ K : Matrix (m ⊕ (l ⊕ n)) (m ⊕ (l ⊕ n)) ℂ, K.PosDef → subGram (quotGram K) = quotGram (K.submatrix (Sum.map id Sum.inl) (Sum.map id Sum.inl)) ∧ quotGram (quotGram K) = quotGram (K.submatrix (Equiv.sumAssoc m l n) (Equiv.sumAssoc m l n))) ∧ ∀ (m' l' : Type) [Fintype m'] [Fintype l'] [DecidableEq m'] (e : m' ≃ m) (f : l' → l) (K : Matrix (m ⊕ l) (m ⊕ l) ℂ), quotGram (K.submatrix (Sum.map e f) (Sum.map e f)) = (quotGram K).submatrix f f := by sorry
