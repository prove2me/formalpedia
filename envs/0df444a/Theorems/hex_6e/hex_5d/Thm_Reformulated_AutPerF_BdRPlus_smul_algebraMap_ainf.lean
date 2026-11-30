-- Prove2me | Theorems.hex_6e.hex_5d.Thm_Reformulated_AutPerF_BdRPlus_smul_algebraMap_ainf
-- name    : Reformulated.AutPerF.BdRPlus.smul_algebraMap_ainf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T02:24:42.513581+00:00
-- url     : https://prove2.me/theorems/6e5d1cb1-8067-4494-827d-605fdf824185
-- title:
--   Bd RPlus: smul algebra Map ainf
-- statement:
--   The Bd RPlus construction uses the smul algebra Map ainf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L150-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/IntegralCasts/CrystallinePeriods/Action.lean#L150-L151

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

theorem Reformulated.AutPerF.BdRPlus.smul_algebraMap_ainf (g : G) (x : Ainf p R) :
    g • algebraMap _ (BdRPlus p R) x = algebraMap _ _ (g • x) := by sorry
