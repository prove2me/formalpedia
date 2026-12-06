-- Prove2me | Theorems.hex_b5.hex_9c.Thm_GlobalTheory_FullRankCoinv_LeftScale_Y0_mul_transpose
-- name    : GlobalTheory.FullRankCoinv.LeftScale.Y0_mul_transpose
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T06:49:01.702103+00:00
-- url     : https://prove2.me/theorems/b59c378a-0a30-5840-bdde-35e3bdc126bc
-- title:
--   Left Scale: Y0 mul transpose
-- statement:
--   The Left Scale construction uses the Y0 mul transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqMulMatIntOrbO.lean#L16-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqMulMatIntOrbO.lean#L16-L23

import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_19.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRk
import Definitions.hex_ed.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatIntIndicatorNeZero
import Definitions.hex_d0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClopenIntegrabilityFullRankOrbit
import Definitions.hex_b0.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankNormalFormOrbit
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_9a.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqMulMatIntOrbO
import Theorems.hex_58.hex_41.Thm_GlobalTheory_FullRankOnto_Y0_mul_transpose
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.SplitFlip GlobalTheory.SplitWeil
open scoped Matrix
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL
open GlobalTheory GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.LeftScale

theorem GlobalTheory.FullRankCoinv.LeftScale.Y0_mul_transpose {k : Type} [Field k] {n d : ℕ} (hnd : n ≤ d) : Y0 k n d * (Y0 k n d)ᵀ = 1 := by sorry
