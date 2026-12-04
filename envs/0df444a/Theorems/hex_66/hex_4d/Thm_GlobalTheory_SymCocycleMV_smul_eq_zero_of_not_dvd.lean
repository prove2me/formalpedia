-- Prove2me | Theorems.hex_66.hex_4d.Thm_GlobalTheory_SymCocycleMV_smul_eq_zero_of_not_dvd
-- name    : GlobalTheory.SymCocycleMV.smul_eq_zero_of_not_dvd
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T09:41:13.058695+00:00
-- url     : https://prove2.me/theorems/664dee20-4f85-5253-8692-de8124580e1e
-- title:
--   Sym Cocycle MV: smul eq zero of not dvd
-- statement:
--   The Sym Cocycle MV construction uses the smul eq zero of not dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L60-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqSmulProdChoose.lean#L60-L63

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
omit hp

theorem GlobalTheory.SymCocycleMV.smul_eq_zero_of_not_dvd (hu : ∀ k : ℕ, Nat.Coprime k p → Function.Bijective fun m : M => k • m)
    (hpp : p.Prime) {k : ℕ} (hk : ¬ p ∣ k) {m : M} (h : k • m = 0) : m = 0 := by sorry
