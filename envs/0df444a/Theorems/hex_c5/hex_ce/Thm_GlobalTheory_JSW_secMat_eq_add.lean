-- Prove2me | Theorems.hex_c5.hex_ce.Thm_GlobalTheory_JSW_secMat_eq_add
-- name    : GlobalTheory.JSW.secMat_eq_add
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:10:13.256476+00:00
-- url     : https://prove2.me/theorems/c5cec8a3-1586-5bce-b9ba-c13d3484284b
-- title:
--   JSW: sec Mat eq add
-- statement:
--   The JSW construction uses the sec Mat eq add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecMatEqAdd.lean#L77-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecMatEqAdd.lean#L77-L82

import Definitions.hex_b0.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableToGLEntry
import Definitions.hex_62.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentLowerRowsLeviSetClosedSubgroupStatement
import Definitions.hex_05.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecMatEqAdd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory GlobalTheory.JSW
open scoped FourierTransform ContDiff
noncomputable section
open GlobalTheory GlobalTheory.JSW
variable {n : ℕ}
open scoped Matrix

theorem GlobalTheory.JSW.secMat_eq_add (ρ j : Fin n) (v : Fin n → ℂ) : secMat ρ j v = secMat ρ j 0 + secLin ρ v := by sorry
