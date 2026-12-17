-- Prove2me | Theorems.hex_bb.hex_67.Thm_GlobalTheory_LineForm_PolyId_eval_map_aeval
-- name    : GlobalTheory.LineForm.PolyId.eval_map_aeval
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:20:27.233538+00:00
-- url     : https://prove2.me/theorems/bb67d17b-eafb-5dd2-9c2d-55b4ea92f51b
-- title:
--   Poly Id: eval map aeval
-- statement:
--   The Poly Id construction uses the eval map aeval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingBinomialSumEqPolynomial.lean#L137-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingBinomialSumEqPolynomial.lean#L137-L145

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_cd.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AevalFibPowExplicit
import Definitions.hex_2a.hex_26.Def_ReciprocityTheory_GeometryOfNumbers_PluriharmonicAnalysis_LogDetSt
import Definitions.hex_8c.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingBinomialSumEqPolynomial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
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
open MvPolynomial GlobalTheory.LineForm
open GlobalTheory GlobalTheory.LineForm GlobalTheory.LineForm.PolyId

theorem GlobalTheory.LineForm.PolyId.eval_map_aeval (P : MvPolynomial (Fin 2) ℝ) (z : Fin 2 → ℂ) :
    eval z ((aeval ![X 0 + X 1, X 0 * X 1] P : MvPolynomial (Fin 2) ℝ).map (algebraMap ℝ ℂ)) =
      eval ![z 0 + z 1, z 0 * z 1] (P.map (algebraMap ℝ ℂ)) := by sorry
