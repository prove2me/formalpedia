-- Prove2me | Theorems.hex_64.hex_98.Thm_GlobalTheory_FlagForm_bcForm_eq_blkForm_sub_toForm_pLow
-- name    : GlobalTheory.FlagForm.bcForm_eq_blkForm_sub_toForm_pLow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:01:33.88522+00:00
-- url     : https://prove2.me/theorems/6498a208-db71-5036-b7ab-e9ff8791935d
-- title:
--   Flag Form: bc Form eq blk Form sub to Form p Low
-- statement:
--   The Flag Form construction uses the bc Form eq blk Form sub to Form p Low property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryFormEqBlockMinusLow.lean#L7-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryFormEqBlockMinusLow.lean#L7-L37

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_e4.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryFormEqBlockMinusLow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly GlobalTheory.FlagForm Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagForm

theorem GlobalTheory.FlagForm.bcForm_eq_blkForm_sub_toForm_pLow (ι : Type) [Fintype ι] [DecidableEq ι] (N j : ℕ) (τ : ι) :
    (bcForm τ : FormPol ι N) = blkForm j τ - toForm (pLow j τ 1 : Pol ι N) := by sorry
