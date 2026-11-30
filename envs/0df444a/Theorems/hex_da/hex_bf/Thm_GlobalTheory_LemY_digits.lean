-- Prove2me | Theorems.hex_da.hex_bf.Thm_GlobalTheory_LemY_digits
-- name    : GlobalTheory.LemY.digits
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T10:45:36.850443+00:00
-- url     : https://prove2.me/theorems/dabf029a-7053-4ca1-96a1-06de807d9c2d
-- title:
--   Lem Y: digits
-- statement:
--   The Lem Y construction uses the digits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffAddPPowMulLt.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffAddPPowMulLt.lean#L8-L24

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFrobeniusCharP
import Definitions.hex_09.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffAddPPowMulLt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory GlobalTheory.LemY

theorem GlobalTheory.LemY.digits (p : ℕ) [Fact p.Prime] (S K : Type) [CommRing S] [IsDomain S] [ValuationRing S] [CharP S p]
    [PerfectRing S p] [Field K] [Algebra S K] [IsFractionRing S K] [CharP K p] [PerfectRing K p] (d : ℕ)
    (U : Matrix (Fin d) (Fin d) (WittVector p S)) (Y : Fin d → WittVector p K)
    (hY : ∀ i, WittVector.frobenius (Y i) = (U.map (WittVector.map (algebraMap S K)) *ᵥ Y) i) (n : ℕ) :
    ∃ (B Z : Fin d → WittVector p S) (Yn : Fin d → WittVector p K),
      (∀ i, Y i = WittVector.map (algebraMap S K) (B i) + (p : WittVector p K) ^ n * Yn i) ∧
      ∀ i, WittVector.frobenius (Yn i) = (U.map (WittVector.map (algebraMap S K)) *ᵥ Yn) i
        + WittVector.map (algebraMap S K) (Z i) := by sorry
