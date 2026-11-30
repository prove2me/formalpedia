-- Prove2me | Theorems.hex_c7.hex_46.Thm_GlobalTheory_IndefiniteRowSideFullHecke_EpsilonPairingZeta_pairingO_toO
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.pairingO_toO
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T00:06:09.034252+00:00
-- url     : https://prove2.me/theorems/c7469576-f9ad-53d8-a318-cf75a4edd48f
-- title:
--   Epsilon Pairing Zeta: pairing O to O
-- statement:
--   The Epsilon Pairing Zeta construction uses the pairing O to O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/EpsilonPairingZeta.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/EpsilonPairingZeta.lean#L60-L70

import Mathlib
import Definitions.hex_d3.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToSpanSingletonConstGenInjective
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_88.hex_c8.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_EpsilonPairingZeta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open WittVector Ideal Matrix
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta
open GlobalTheory.PDivGroup GlobalTheory.Sandwich
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O]

theorem GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta.pairingO_toO [IsDomain O] {ε : PreTilt O p} (hε : IsPrimitiveSystem ε)
    {G : PDivGroup p O} {h : ℕ} (e : G.Tate ≃ₗ[ℤ_[p]] (Fin h → ℤ_[p])) (t : G.Tate)
    (χ : G.dual.Tate) : pairingO hε e (toO e t) χ = padicToO p O (epsPairing hε G t χ) := by sorry
