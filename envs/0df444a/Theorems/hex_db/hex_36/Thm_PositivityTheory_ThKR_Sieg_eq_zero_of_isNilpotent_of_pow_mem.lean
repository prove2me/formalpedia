-- Prove2me | Theorems.hex_db.hex_36.Thm_PositivityTheory_ThKR_Sieg_eq_zero_of_isNilpotent_of_pow_mem
-- name    : PositivityTheory.ThKR.Sieg.eq_zero_of_isNilpotent_of_pow_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:50.986012+00:00
-- url     : https://prove2.me/theorems/db364bbf-b00b-5cf8-8b35-743398a10a83
-- title:
--   Sieg: eq zero of is Nilpotent of pow mem
-- statement:
--   The Sieg construction uses the eq zero of is Nilpotent of pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L99-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L99-L137

import Definitions.hex_4b.hex_37.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelMod
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_35.hex_e0.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelGood
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open Topology Set Matrix
open Formalism.UG (cT cT_mul cT_one)
open PositivityTheory PositivityTheory.ThKR PositivityTheory.ThKR.Sieg

theorem PositivityTheory.ThKR.Sieg.eq_zero_of_isNilpotent_of_pow_mem {n : ℕ} {N : Matrix (Fin n) (Fin n) ℂ} (hN : IsNilpotent N)
    {C : Set (Matrix (Fin n) (Fin n) ℂ)} (hC : IsCompact C) (hp : ∀ j : ℕ, (1 + N) ^ j ∈ C) : N = 0 := by sorry
