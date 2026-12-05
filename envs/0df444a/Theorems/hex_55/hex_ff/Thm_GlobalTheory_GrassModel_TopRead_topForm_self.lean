-- Prove2me | Theorems.hex_55.hex_ff.Thm_GlobalTheory_GrassModel_TopRead_topForm_self
-- name    : GlobalTheory.GrassModel.TopRead.topForm_self
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:02:01.249622+00:00
-- url     : https://prove2.me/theorems/55ff4e8f-a9a8-5317-8ed7-00d29922afcc
-- title:
--   Top Read: top Form self
-- statement:
--   The Top Read construction uses the top Form self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffEqTensorSquareTopCoefficient.lean#L54-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/TopDegreeFormCoeffEqTensorSquareTopCoefficient.lean#L54-L55

import Mathlib
import Definitions.hex_8c.hex_1f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__InterPolyProdSum_e3635b4e67110d13
import Definitions.hex_01.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VecMulVecComm
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopDegreeFormCoeffEqTensorSquareTopCoefficient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial TensorProduct
open GlobalTheory GlobalTheory.GrassModel GlobalTheory.GrassModel.TopRead
variable {n : ℕ}

theorem GlobalTheory.GrassModel.TopRead.topForm_self (v : Fin n → Fin n → ℂ) : topForm n n v = (Pi.basisFun ℂ (Fin n)).det v := by sorry
