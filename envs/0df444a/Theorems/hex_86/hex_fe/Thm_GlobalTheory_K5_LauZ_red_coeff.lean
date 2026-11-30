-- Prove2me | Theorems.hex_86.hex_fe.Thm_GlobalTheory_K5_LauZ_red_coeff
-- name    : GlobalTheory.K5.LauZ.red_coeff
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T16:13:48.138018+00:00
-- url     : https://prove2.me/theorems/86fe46f3-e8fb-5623-89da-d56dd8423d63
-- title:
--   Lau Z: red coeff
-- statement:
--   The Lau Z construction uses the red coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesPadicExistsPthPowerCombination.lean#L25-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LaurentSeriesPadicExistsPthPowerCombination.lean#L25-L25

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

theorem GlobalTheory.K5.LauZ.red_coeff (f : Lau p) (n : ℤ) : (red p f).coeff n = PadicInt.toZMod (f.coeff n) := by sorry
