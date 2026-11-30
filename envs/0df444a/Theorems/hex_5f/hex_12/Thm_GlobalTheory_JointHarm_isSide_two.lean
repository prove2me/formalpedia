-- Prove2me | Theorems.hex_5f.hex_12.Thm_GlobalTheory_JointHarm_isSide_two
-- name    : GlobalTheory.JointHarm.isSide_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T09:31:36.173053+00:00
-- url     : https://prove2.me/theorems/5f122eed-5c20-492d-9c92-410bb6b38822
-- title:
--   Joint Harm: is Side two
-- statement:
--   The Joint Harm construction uses the is Side two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L187-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/PderivEqZeroOfColOp.lean#L187-L197

import Mathlib
import Definitions.hex_60.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LineKroneckerRightMatrixConjTranspose
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PderivEqZeroOfColOp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.FockAlg
open GlobalTheory GlobalTheory.JointHarm
variable {σ : Type} {p q r s : ℕ}
variable {e : Ln p q r s → σ} (he : Function.Injective e)
include he
omit he

theorem GlobalTheory.JointHarm.isSide_two : IsSide (Prod.swap : Ln r s p q → Ln p q r s) (fockAct2 p q r s) := by sorry
