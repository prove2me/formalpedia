-- Prove2me | Theorems.hex_78.hex_02.Thm_GlobalTheory_MapNMul_cc_nmul
-- name    : GlobalTheory.MapNMul.cc_nmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T21:15:01.831721+00:00
-- url     : https://prove2.me/theorems/7802a0e5-67f5-59ac-9a85-a15f2b8e7167
-- title:
--   Map NMul: cc nmul
-- statement:
--   The Map NMul construction uses the cc nmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NmulSucc.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NmulSucc.lean#L21-L30

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_cc.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmulSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.MapNMul

theorem GlobalTheory.MapNMul.cc_nmul {R : Type} [CommRing R] {d : ℕ} (μ : Fin d → MvPowerSeries (Fin d ⊕ Fin d) R)
    (hμ : ∀ i, constantCoeff (μ i) = 0) : ∀ (k : ℕ) (i : Fin d), constantCoeff (nmul μ k i) = 0 := by sorry
