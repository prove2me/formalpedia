-- Prove2me | Theorems.hex_76.hex_3a.Thm_PositivityTheory_ThKR_Sieg_cT_pow
-- name    : PositivityTheory.ThKR.Sieg.cT_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:16:48.796964+00:00
-- url     : https://prove2.me/theorems/763a0615-b629-5fae-92ff-17ec1a57fc0a
-- title:
--   Sieg: c T pow
-- statement:
--   The Sieg construction uses the c T pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L43-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L43-L46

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
variable {R : Type} [CommRing R] {s : R →+* R} {n k : ℕ} {J : Matrix (Fin n) (Fin n) R} {X Y : Matrix (Fin n) (Fin k) R}

theorem PositivityTheory.ThKR.Sieg.cT_pow (P : Matrix (Fin k) (Fin k) R) (m : ℕ) : cT s (P ^ m) = cT s P ^ m := by sorry
