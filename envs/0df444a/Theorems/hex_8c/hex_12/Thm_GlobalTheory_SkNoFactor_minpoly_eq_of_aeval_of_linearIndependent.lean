-- Prove2me | Theorems.hex_8c.hex_12.Thm_GlobalTheory_SkNoFactor_minpoly_eq_of_aeval_of_linearIndependent
-- name    : GlobalTheory.SkNoFactor.minpoly_eq_of_aeval_of_linearIndependent
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:55.37471+00:00
-- url     : https://prove2.me/theorems/8c12d6c1-5763-5840-bcf7-ce49c836b2f9
-- title:
--   Sk No Factor: minpoly eq of aeval of linear Independent
-- statement:
--   The Sk No Factor construction uses the minpoly eq of aeval of linear Independent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinpolyEqOfAevalOfLinearIndependent.lean#L11-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MinpolyEqOfAevalOfLinearIndependent.lean#L11-L29

import Mathlib
import Definitions.hex_d9.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsUnitMemOfSpanBaseChange
import Definitions.hex_cf.hex_f2.Def_GroundTheory_Brauer_BaseChangeCSA
import Definitions.hex_c2.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorRatAlgebraDecompFactorwiseStatement
import Definitions.hex_11.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyEqOfAevalOfLinearIndependent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Polynomial
open GlobalTheory GlobalTheory.SkNoFactor

theorem GlobalTheory.SkNoFactor.minpoly_eq_of_aeval_of_linearIndependent {L A : Type} [Field L] [Ring A] [Algebra L A]
    (p : L[X]) (y : A) (hm : p.Monic) (hy : aeval y p = 0)
    (hind : ∀ c : Fin p.natDegree → L, ∑ j, c j • y ^ (j : ℕ) = 0 → c = 0) : minpoly L y = p := by sorry
