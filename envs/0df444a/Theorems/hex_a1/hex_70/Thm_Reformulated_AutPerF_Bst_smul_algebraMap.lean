-- Prove2me | Theorems.hex_a1.hex_70.Thm_Reformulated_AutPerF_Bst_smul_algebraMap
-- name    : Reformulated.AutPerF.Bst.smul_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:02:51.797983+00:00
-- url     : https://prove2.me/theorems/a1706ec9-45b4-5c7c-8daf-46a8d82581eb
-- title:
--   Bst: smul algebra Map
-- statement:
--   The Bst construction uses the smul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L162-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L162-L163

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

theorem Reformulated.AutPerF.Bst.smul_algebraMap (g : G) (x : Bcris p R) :
    g • algebraMap _ (Bst p R) x = algebraMap _ _ (g • x) := by sorry
