-- Prove2me | Theorems.hex_ce.hex_1a.Thm_GlobalTheory_SymCocycleMV_not_dvd_choose_pow_mul_add
-- name    : GlobalTheory.SymCocycleMV.not_dvd_choose_pow_mul_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:05.689579+00:00
-- url     : https://prove2.me/theorems/ce1a9b4a-1d70-5724-b761-438833b2f676
-- title:
--   Sym Cocycle MV: not dvd choose pow mul add
-- statement:
--   The Sym Cocycle MV construction uses the not dvd choose pow mul add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L22-L41

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_38.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqSmulProdChoose
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
set_option autoImplicit false
open GlobalTheory GlobalTheory.SymCocycleMV

theorem GlobalTheory.SymCocycleMV.not_dvd_choose_pow_mul_add (p : ℕ) [hp : Fact p.Prime] :
    ∀ (s A B : ℕ), B < p ^ s → ¬ p ∣ (p ^ s * A + B).choose B := by sorry
