-- Prove2me | Theorems.hex_97.hex_91.Thm_GlobalTheory_LcImage_eval_zero_polyR
-- name    : GlobalTheory.LcImage.eval_zero_polyR
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T22:43:33.122098+00:00
-- url     : https://prove2.me/theorems/979146c4-3ad1-5f51-9ad5-b1fd1f61748b
-- title:
--   Lc Image: eval zero poly R
-- statement:
--   The Lc Image construction uses the eval zero poly R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentMonodromyImageValuation.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BreuilKisinDescentMonodromyImageValuation.lean#L13-L15

import Mathlib
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ImagePolynomialAction
import Definitions.hex_3f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffZeroSmulMemMapOfAevalMulEqZero
import Definitions.hex_2d.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TameDescentConnectionSemisimpleEigenvaluesStatement
import Definitions.hex_e6.hex_72.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentOperatorPreservesLatticeStatement
import Definitions.hex_0c.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinDescentMonodromyImageValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.BK
open GlobalTheory GlobalTheory.LcImage
open GlobalTheory.IndefiniteRowSideFullHecke.ImagePolynomialAction

theorem GlobalTheory.LcImage.eval_zero_polyR (l e : ℕ) (U : Finset ℤ) (η : ℕ) :
    (polyR l e U η).eval 0 = ∏ n ∈ (shifts U η).erase 0, (-(n * e * l)) := by sorry
