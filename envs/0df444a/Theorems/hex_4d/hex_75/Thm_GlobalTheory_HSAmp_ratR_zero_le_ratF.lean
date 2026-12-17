-- Prove2me | Theorems.hex_4d.hex_75.Thm_GlobalTheory_HSAmp_ratR_zero_le_ratF
-- name    : GlobalTheory.HSAmp.ratR_zero_le_ratF
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:07:47.373391+00:00
-- url     : https://prove2.me/theorems/4d75ac2b-4424-57d4-b567-8e9a692df636
-- title:
--   HSAmp: rat R zero le rat F
-- statement:
--   The HSAmp construction uses the rat R zero le rat F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormAevalTraceFormLeFibreValues.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormAevalTraceFormLeFibreValues.lean#L25-L27

import Mathlib
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_83.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsRootMapMinpolyIffExistsRingHomExtension
import Definitions.hex_82.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormAevalTraceFormLeFibreValues
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology MvPolynomial GlobalTheory.HSAmp
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HSAmp
variable {K : Type} [Field K] {D : ℕ}

theorem GlobalTheory.HSAmp.ratR_zero_le_ratF (x : Fin (D + 1) → K) (h0 : x 0 ≠ 0) : ratR x 0 ≤ (ratF x).toSubring := by sorry
