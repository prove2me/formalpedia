-- Prove2me | Theorems.hex_86.hex_92.Thm_GlobalTheory_GLm_TraceTail_entN_br
-- name    : GlobalTheory.GLm.TraceTail.entN_br
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T21:49:57.225037+00:00
-- url     : https://prove2.me/theorems/86920490-e13b-544e-a892-866309b0edeb
-- title:
--   Trace Tail: ent N br
-- statement:
--   The Trace Tail construction uses the ent N br property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L128-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsUnitOfIsUniUp.lean#L128-L131

import Mathlib
import Definitions.hex_74.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsMirClass
import Definitions.hex_63.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsUnitOfIsUniUp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLm GlobalTheory.GLm.TraceTail
open Polynomial Formalism.MainNotions.ArithmeticCylinders GlobalTheory.GLq GlobalTheory.GLm
open scoped Classical
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLm.TraceTail.entN_br {n : ℕ} (k r : ℕ) (M : Mt g n) {a b : ℕ} (ha : a < r) (hb : b < r) :
    entN (br k r M) a b = entN M (k + a) (k + b) := by sorry
