-- Prove2me | Theorems.hex_d9.hex_96.Thm_GlobalTheory_le_height_span_range_X_mvPolynomial
-- name    : GlobalTheory.le_height_span_range_X_mvPolynomial
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:32:39.427815+00:00
-- url     : https://prove2.me/theorems/d9963f0e-df0c-5ad9-ace6-a7ad864b75bc
-- title:
--   Global Theory: le height span range X mv Polynomial
-- statement:
--   The Global Theory construction uses the le height span range X mv Polynomial property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeHeightSpanRangeXMvPolynomial.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeHeightSpanRangeXMvPolynomial.lean#L30-L36

import Mathlib
import Definitions.hex_df.hex_44.Def_ReciprocityTheory_CommutativeAlgebra_PolynomialHeights_HeightAddRingKrullDimQuotientMvPolynomialField
import Definitions.hex_ee.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeHeightSpanRangeXMvPolynomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
open GlobalTheory

theorem GlobalTheory.le_height_span_range_X_mvPolynomial : ∀ (k : Type) [Field k] (n : ℕ), ((n : ℕ∞)) ≤ (Ideal.span (Set.range (fun i : Fin n => (MvPolynomial.X i : MvPolynomial (Fin n) k)))).height := by sorry
