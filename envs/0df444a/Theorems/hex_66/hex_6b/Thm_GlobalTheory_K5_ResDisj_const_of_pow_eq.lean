-- Prove2me | Theorems.hex_66.hex_6b.Thm_GlobalTheory_K5_ResDisj_const_of_pow_eq
-- name    : GlobalTheory.K5.ResDisj.const_of_pow_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T16:48:47.666245+00:00
-- url     : https://prove2.me/theorems/666b79c8-865b-5063-9b1d-a09f97da69e8
-- title:
--   Res Disj: const of pow eq
-- statement:
--   The Res Disj construction uses the const of pow eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResidueLinearDisjointnessCoeffLtOne.lean#L13-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ResidueLinearDisjointnessCoeffLtOne.lean#L13-L32

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_bc.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGaloisInvariantValuationIntegersEqIntegral
import Definitions.hex_b4.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LaurentSeriesPadicExistsPthPowerCombination
import Definitions.hex_37.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResidueLinearDisjointnessCoeffLtOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups NNReal
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.ResDisj
variable {p : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.K5.ResDisj.const_of_pow_eq {f : ℕ} (hf : f ≠ 0) (a : LaurentSeries (ZMod p)) (ha : a ^ p ^ f = a) :
    a = HahnSeries.C (a.coeff 0) := by sorry
