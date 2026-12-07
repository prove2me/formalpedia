-- Prove2me | Theorems.hex_7b.hex_b3.Thm_GlobalTheory_CxForm_ChernDbar_coeff_charpolyRev_map
-- name    : GlobalTheory.CxForm.ChernDbar.coeff_charpolyRev_map
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T19:33:06.55846+00:00
-- url     : https://prove2.me/theorems/7bb390f8-dcb3-533d-9ebc-2d1485b93b89
-- title:
--   Chern Dbar: coeff charpoly Rev map
-- statement:
--   The Chern Dbar construction uses the coeff charpoly Rev map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicDbarChernFormOfGramMatrixEqZero.lean#L142-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AntiholomorphicDbarChernFormOfGramMatrixEqZero.lean#L142-L147

import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_7d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedFormsMulClosed
import Definitions.hex_ff.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiholomorphicDbarChernFormOfGramMatrixEqZero
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map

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
open Set Matrix Filter Topology
open GlobalTheory.HermFrame GlobalTheory.CxForm
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec chernPoly curvPoly)
open scoped ContDiff ComplexOrder
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.ChernDbar
variable {n : ℕ}

theorem GlobalTheory.CxForm.ChernDbar.coeff_charpolyRev_map {A B r : Type} [CommRing A] [CommRing B] [Fintype r] [DecidableEq r] (f : A →+* B)
    (M : Matrix r r A) (j : ℕ) : (M.map f).charpolyRev.coeff j = f (M.charpolyRev.coeff j) := by sorry
