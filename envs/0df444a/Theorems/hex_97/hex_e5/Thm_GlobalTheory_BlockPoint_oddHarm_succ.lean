-- Prove2me | Theorems.hex_97.hex_e5.Thm_GlobalTheory_BlockPoint_oddHarm_succ
-- name    : GlobalTheory.BlockPoint.oddHarm_succ
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:39:00.896626+00:00
-- url     : https://prove2.me/theorems/97e5fc42-8b8c-5af4-a37f-87c519d2d01c
-- title:
--   Block Point: odd Harm succ
-- statement:
--   The Block Point construction uses the odd Harm succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OddHarmZero.lean#L19-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OddHarmZero.lean#L19-L19

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_d4.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OfSwap2
import Definitions.hex_16.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OddHarmZero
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
open MvPolynomial GlobalTheory.CovTest
open GlobalTheory GlobalTheory.BlockPoint

theorem GlobalTheory.BlockPoint.oddHarm_succ (k : ℕ) : oddHarm (k + 1) = oddHarm k + 1 / (2 * (k : ℝ) + 1) := by sorry
