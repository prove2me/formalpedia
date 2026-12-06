-- Prove2me | Theorems.hex_af.hex_ae.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_good
-- name    : GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.good
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:11:39.752749+00:00
-- url     : https://prove2.me/theorems/afae742b-6e58-5426-a8c4-93125a7ed045
-- title:
--   Block Evaluation Off Diagonal: good
-- statement:
--   The Block Evaluation Off Diagonal construction uses the good property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L86-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L86-L115

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_bd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolynomialBlockTimesConjDetPower
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Matrix
open GlobalTheory.PsCo.Pc1 (Mat Poly ev blockAlg detbP)
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.PsCo GlobalTheory.PsCo.PcEF GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal
variable {n : ℕ}

theorem GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.good (ε : Fin n → Bool) (P : Poly n) : Good ε P := by sorry
