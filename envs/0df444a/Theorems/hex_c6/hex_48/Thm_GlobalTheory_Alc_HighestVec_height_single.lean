-- Prove2me | Theorems.hex_c6.hex_48.Thm_GlobalTheory_Alc_HighestVec_height_single
-- name    : GlobalTheory.Alc.HighestVec.height_single
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:24:57.681655+00:00
-- url     : https://prove2.me/theorems/c6483d50-15c4-5fab-8079-7cedd10a3d92
-- title:
--   Highest Vec: height single
-- statement:
--   The Highest Vec construction uses the height single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDominantHighestVectorOfLtStable.lean#L29-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsDominantHighestVectorOfLtStable.lean#L29-L30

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

theorem GlobalTheory.Alc.HighestVec.height_single (N : ℕ) (a : Fin N) : height N (Pi.single a 1) = N - a.val := by sorry
