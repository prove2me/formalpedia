-- Prove2me | Theorems.hex_51.hex_da.Thm_GlobalTheory_K5_LauZ_red_lift
-- name    : GlobalTheory.K5.LauZ.red_lift
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T16:14:23.855245+00:00
-- url     : https://prove2.me/theorems/51da6486-ff08-5fe7-b775-2442aad13704
-- title:
--   Lau Z: red lift
-- statement:
--   The Lau Z construction uses the red lift property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesPadicExistsPthPowerCombination.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesPadicExistsPthPowerCombination.lean#L32-L36

import Mathlib
import Definitions.hex_22.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CosetTrace
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_6d.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesEqSumSingleMulPowStatement
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesPadicExistsPthPowerCombination
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.AlmostEt GlobalTheory.K5
open scoped NNReal
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.LauZ
variable (p : ℕ) [hp : Fact p.Prime]

theorem GlobalTheory.K5.LauZ.red_lift (F : LaurentSeries (ZMod p)) : red p (lift p F) = F := by sorry
