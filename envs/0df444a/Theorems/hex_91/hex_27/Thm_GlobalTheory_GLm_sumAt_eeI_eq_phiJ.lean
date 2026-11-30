-- Prove2me | Theorems.hex_91.hex_27.Thm_GlobalTheory_GLm_sumAt_eeI_eq_phiJ
-- name    : GlobalTheory.GLm.sumAt_eeI_eq_phiJ
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T20:53:05.353387+00:00
-- url     : https://prove2.me/theorems/91279250-99da-5e72-8767-aae61cfeb3d4
-- title:
--   GLm: sum At ee I eq phi J
-- statement:
--   The GLm construction uses the sum At ee I eq phi J property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumGraphEqSumEntN.lean#L120-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SumGraphEqSumEntN.lean#L120-L183

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_10.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SumGraphEqSumEntN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.sumAt_eeI_eq_phiJ {N : ℕ} (k s : ℕ) (hN : N = k + 2 * s + 1) (M : Mt g N) :
    sumAt (eeI k s) M = phiJ k s M := by sorry
