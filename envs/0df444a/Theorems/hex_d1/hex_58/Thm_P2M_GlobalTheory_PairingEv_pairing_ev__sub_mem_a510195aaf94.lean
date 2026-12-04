-- Prove2me | Theorems.hex_d1.hex_58.Thm_P2M_GlobalTheory_PairingEv_pairing_ev__sub_mem_a510195aaf94
-- name    : P2M_GlobalTheory_PairingEv_pairing_ev__sub_mem_a510195aaf94
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:43:51.414105+00:00
-- url     : https://prove2.me/theorems/d15867c5-e173-5b33-a67f-26d1a29cc4d5
-- title:
--   P2 M Global Theory Pairing Ev pairing ev  sub mem a510195aaf94: P2 M Global Theory Pairing Ev pairing ev  sub mem a510195aaf94
-- statement:
--   The P2 M Global Theory Pairing Ev pairing ev  sub mem a510195aaf94 construction uses the P2 M Global Theory Pairing Ev pairing ev  sub mem a510195aaf94 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPairingChartPartialDerivativeModMax.lean#L73-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DualPairingChartPartialDerivativeModMax.lean#L73-L114

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_5e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvDer
import Definitions.hex_1a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstEqZeroOfDegreeLt
import Definitions.hex_e4.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstRestrictSumVariables
import Definitions.hex_9d.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualPairingChartPartialDerivativeModMax
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat GlobalTheory.LawDer
open TensorProduct
open GlobalTheory GlobalTheory.PairingEv

theorem P2M_GlobalTheory_PairingEv_pairing_ev__sub_mem_a510195aaf94 : ∀ (p : ℕ) (O : Type) [CommRing O] (G : PDivGroup p O) (d : ℕ) (c : QLog.Chart G d) (n : ℕ) (m : Ideal O), (p : O) ∈ m → ∀ (u : Fin d → O) (φ : G.dual.A n), (∀ F, φ (c.ev n F) - ∑ i, u i * lin F i ∈ m) → ∀ (ψ : G.A n →ₗ[O] O) (H : MvPowerSeries (Fin d ⊕ Fin d) O), LinearMap.mul' O O (TensorProduct.map ψ φ.ofConv (c.ev₂ n H)) - ψ (c.ev n (∑ i, u i • atZero (pderiv O (Sum.inr i) H))) ∈ m := by sorry

alias «GlobalTheory».«PairingEv».«pairing_ev₂_sub_mem» := P2M_GlobalTheory_PairingEv_pairing_ev__sub_mem_a510195aaf94
