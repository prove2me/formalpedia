-- Prove2me | Theorems.hex_c0.hex_77.Thm_Reformulated_AutPerF_AinfInv_smul_algebraMap
-- name    : Reformulated.AutPerF.AinfInv.smul_algebraMap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:03:26.326919+00:00
-- url     : https://prove2.me/theorems/c077faf2-e82f-408b-b298-aea1b010b88a
-- title:
--   Ainf Inv: smul algebra Map
-- statement:
--   The Ainf Inv construction uses the smul algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L146-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L146-L147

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
omit [IsAdicComplete (span {(p : R)}) R]

theorem Reformulated.AutPerF.AinfInv.smul_algebraMap (g : G) (x : Ainf p R) :
    g • algebraMap _ (AinfInv p R) x = algebraMap _ _ (g • x) := by sorry
