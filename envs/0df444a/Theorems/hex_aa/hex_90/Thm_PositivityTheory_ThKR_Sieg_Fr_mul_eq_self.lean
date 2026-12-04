-- Prove2me | Theorems.hex_aa.hex_90.Thm_PositivityTheory_ThKR_Sieg_Fr_mul_eq_self
-- name    : PositivityTheory.ThKR.Sieg.Fr.mul_eq_self
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:16:26.674534+00:00
-- url     : https://prove2.me/theorems/aa90d21b-ee0b-59ab-a9d9-f17f2121682a
-- title:
--   Fr: mul eq self
-- statement:
--   The Fr construction uses the mul eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L86-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L86-L93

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

theorem PositivityTheory.ThKR.Sieg.Fr.mul_eq_self (h : Fr s J X Y) {b : Matrix (Fin n) (Fin n) R}
    (hb : b * (1 - X * (cT s Y * J) - Y * (cT s X * J)) = 1 - X * (cT s Y * J) - Y * (cT s X * J))
    (Z : Matrix (Fin n) (Fin n) R) (h1 : cT s X * J * Z = 0) (h2 : cT s Y * J * Z = 0) : b * Z = Z := by sorry
