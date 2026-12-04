-- Prove2me | Theorems.hex_d6.hex_3f.Thm_GlobalTheory_SymCocycleMV_tsub_single_ne
-- name    : GlobalTheory.SymCocycleMV.tsub_single_ne
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T21:33:51.108994+00:00
-- url     : https://prove2.me/theorems/d63f9bc4-1022-543b-9a5f-7a88833b071c
-- title:
--   Sym Cocycle MV: tsub single ne
-- statement:
--   The Sym Cocycle MV construction uses the tsub single ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L100-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L100-L105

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
variable {p : ℕ} [hp : Fact p.Prime] {M : Type} [AddCommGroup M] {d : ℕ}

theorem GlobalTheory.SymCocycleMV.tsub_single_ne (n : Fin d →₀ ℕ) (i : Fin d) (q : ℕ) (hq : 0 < q) (hqn : q ≤ n i) :
    n - Finsupp.single i q ≠ n := by sorry
