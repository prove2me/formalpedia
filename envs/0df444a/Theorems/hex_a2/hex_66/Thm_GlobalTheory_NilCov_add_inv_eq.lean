-- Prove2me | Theorems.hex_a2.hex_66.Thm_GlobalTheory_NilCov_add_inv_eq
-- name    : GlobalTheory.NilCov.add_inv_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T14:05:52.608704+00:00
-- url     : https://prove2.me/theorems/a2668870-4ecd-45f6-af12-1bc3573f3cb1
-- title:
--   Nil Cov: add inv eq
-- statement:
--   The Nil Cov construction uses the add inv eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IpLEqZeroOfMemSpan.lean#L75-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IpLEqZeroOfMemSpan.lean#L75-L86

import Mathlib
import Definitions.hex_ac.hex_e1.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_SameKindIsometric
import Definitions.hex_90.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IpLEqZeroOfMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas Formalism.REAL
noncomputable section
open GlobalTheory GlobalTheory.NilCov
variable {n : ℕ} {ε : Fin n → Bool}

theorem GlobalTheory.NilCov.add_inv_eq (g : UJ ε) :
    (uMat g - 1) + Jm ε * (uMat g - 1)ᴴ * Jm ε = -(Jm ε * (uMat g - 1)ᴴ * Jm ε * (uMat g - 1)) := by sorry
