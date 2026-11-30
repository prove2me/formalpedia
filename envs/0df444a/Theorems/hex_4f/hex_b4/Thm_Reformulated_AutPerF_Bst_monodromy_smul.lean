-- Prove2me | Theorems.hex_4f.hex_b4.Thm_Reformulated_AutPerF_Bst_monodromy_smul
-- name    : Reformulated.AutPerF.Bst.monodromy_smul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:49.932049+00:00
-- url     : https://prove2.me/theorems/4fb4009b-e707-43b2-9506-8302c1fe1afe
-- title:
--   Bst: monodromy smul
-- statement:
--   The Bst construction uses the monodromy smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L197-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L197-L198

import Mathlib
import Definitions.hex_09.hex_ff.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_ExistsFactorialMulEqPow
import Definitions.hex_77.hex_1c.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_DeRhamMap
import Definitions.hex_23.hex_20.Def_Development_AutomorphicArithmetic_IntegralCasts_CrystallinePeriods_Action
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ideal
open Reformulated Reformulated.AutPerF
universe u
variable {p : ℕ} [Fact p.Prime]
variable {R : Type u} [CommRing R] {G : Type*} [Group G] [MulSemiringAction G R]
variable [Fact ¬IsUnit (p : R)]
variable [IsAdicComplete (span {(p : R)}) R]

theorem Reformulated.AutPerF.Bst.monodromy_smul (g : G) (x : Bst p R) :
    Bst.monodromy p R (g • x) = g • Bst.monodromy p R x := by sorry
