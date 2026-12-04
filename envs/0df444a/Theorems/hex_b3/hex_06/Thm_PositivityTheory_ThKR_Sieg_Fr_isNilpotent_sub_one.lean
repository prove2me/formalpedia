-- Prove2me | Theorems.hex_b3.hex_06.Thm_PositivityTheory_ThKR_Sieg_Fr_isNilpotent_sub_one
-- name    : PositivityTheory.ThKR.Sieg.Fr.isNilpotent_sub_one
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:15:37.780386+00:00
-- url     : https://prove2.me/theorems/b30663bf-e4c5-5842-87ce-3c7992b1acdd
-- title:
--   Fr: is Nilpotent sub one
-- statement:
--   The Fr construction uses the is Nilpotent sub one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L48-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/SiegelGood.lean#L48-L84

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

theorem PositivityTheory.ThKR.Sieg.Fr.isNilpotent_sub_one (h : Fr s J X Y) {U : Matrix (Fin n) (Fin n) R} (hU : cT s U * J * U = J)
    {B : Matrix (Fin k) (Fin k) R} (hB : U * X = X * B) (hBt : B.BlockTriangular id) (hd : ∀ i, B i i = 1)
    (A : Matrix (Fin k) (Fin n) R) (hA : ∀ Z : Matrix (Fin n) (Fin n) R, cT s X * J * Z = 0 → (U - 1) * Z = X * (A * Z)) :
    IsNilpotent (U - 1) := by sorry
