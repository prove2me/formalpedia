-- Prove2me | Theorems.hex_99.hex_75.Thm_GlobalTheory_CharPair_Down_pderiv_w_detR_pow
-- name    : GlobalTheory.CharPair.Down.pderiv_w_detR_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T16:46:07.538051+00:00
-- url     : https://prove2.me/theorems/99758bac-7fd9-59f4-9d87-c464b7fd9b01
-- title:
--   Down: pderiv w det R pow
-- statement:
--   The Down construction uses the pderiv w det R pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionLowerLeftCommutesEmbedding.lean#L124-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionLowerLeftCommutesEmbedding.lean#L124-L126

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_be.hex_97.Def_ReciprocityTheory_SemistableReduction_AlgebraicIndependentOfDerivations
import Definitions.hex_ce.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionLowerLeftCommutesEmbedding
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
noncomputable section
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.Down
variable {P Q R : ℕ}

theorem GlobalTheory.CharPair.Down.pderiv_w_detR_pow (h : P ≤ R) (k : ℕ) (b : Fin Q) (c : Fin R) :
    pderiv (Sum.inr b, Sum.inl c) (detR P Q R h ^ k) = 0 := by sorry
