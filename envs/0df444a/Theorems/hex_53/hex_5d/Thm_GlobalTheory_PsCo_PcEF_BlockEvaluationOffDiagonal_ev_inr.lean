-- Prove2me | Theorems.hex_53.hex_5d.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_ev_inr
-- name    : GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.ev_inr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:13:30.81464+00:00
-- url     : https://prove2.me/theorems/535d9dfb-ba37-5d28-b11c-46e0de08fdab
-- title:
--   Block Evaluation Off Diagonal: ev inr
-- statement:
--   The Block Evaluation Off Diagonal construction uses the ev inr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L18-L19

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_bd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolynomialBlockTimesConjDetPower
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

theorem GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.ev_inr (k : Mat n) (a b : Fin n) : ev k (X (Sum.inr (a, b))) = star (k a b) := by sorry
