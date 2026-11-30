-- Prove2me | Theorems.hex_ba.hex_0d.Thm_GlobalTheory_Alc_HighestVec_height_lt_swap
-- name    : GlobalTheory.Alc.HighestVec.height_lt_swap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:12:53.954285+00:00
-- url     : https://prove2.me/theorems/ba0d4dc8-9ce3-57b2-9704-066ce1ea063c
-- title:
--   Highest Vec: height lt swap
-- statement:
--   The Highest Vec construction uses the height lt swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDominantHighestVectorOfLtStable.lean#L32-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDominantHighestVectorOfLtStable.lean#L32-L50

import Mathlib
import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_71.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_RowPolarizationOperatorsActionOnRowWeightStatement
import Definitions.hex_31.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsDominantHighestVectorOfLtStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
noncomputable section
open GlobalTheory GlobalTheory.Alc GlobalTheory.Alc.HighestVec

theorem GlobalTheory.Alc.HighestVec.height_lt_swap (N : ℕ) (μ : Fin N → ℕ) (a b : Fin N) (hab : a < b) (hμ : μ a < μ b) :
    height N μ < height N (μ ∘ Equiv.swap a b) := by sorry
