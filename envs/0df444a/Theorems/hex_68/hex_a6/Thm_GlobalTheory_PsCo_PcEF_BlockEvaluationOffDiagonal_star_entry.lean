-- Prove2me | Theorems.hex_68.hex_a6.Thm_GlobalTheory_PsCo_PcEF_BlockEvaluationOffDiagonal_star_entry
-- name    : GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.star_entry
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T06:41:42.365997+00:00
-- url     : https://prove2.me/theorems/68a64080-3272-519f-bdf2-14c7f3b3fef2
-- title:
--   Block Evaluation Off Diagonal: star entry
-- statement:
--   The Block Evaluation Off Diagonal construction uses the star entry property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactPolynomialBlockTimesConjDetPower.lean#L65-L75

import Definitions.hex_63.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DatumEquiv
import Definitions.hex_bd.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactPolynomialBlockTimesConjDetPower
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj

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

theorem GlobalTheory.PsCo.PcEF.BlockEvaluationOffDiagonal.star_entry {ε : Fin n → Bool} {k : Mat n} (hk : k ∈ Formalism.REAL.Kset ε) (a b : Fin n) :
    star (k a b) = conj k.det * k.adjugate b a := by sorry
