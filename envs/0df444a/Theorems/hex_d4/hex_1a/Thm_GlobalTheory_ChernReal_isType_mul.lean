-- Prove2me | Theorems.hex_d4.hex_1a.Thm_GlobalTheory_ChernReal_isType_mul
-- name    : GlobalTheory.ChernReal.isType_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:44:36.196921+00:00
-- url     : https://prove2.me/theorems/d41afb50-76dc-58d6-bd67-f85d430321d1
-- title:
--   Chern Real: is Type mul
-- statement:
--   The Chern Real construction uses the is Type mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernRealClosed.lean#L52-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondChernRealClosed.lean#L52-L63

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_47.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChernPolyIsHomogeneous
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernFormsFrameIndependentClosedStatement
import Definitions.hex_d3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernRealClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ChernReal
open Matrix Filter Topology MvPolynomial
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.HermFrame GlobalTheory.CxForm
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ComplexConjugate ComplexOrder
variable {n : ℕ}

theorem GlobalTheory.ChernReal.isType_mul {p q p' q' : ℕ} {α β : Alt n} (h : IsType p q α) (h' : IsType p' q' β) :
    IsType (p + p') (q + q') (α * β) := by sorry
