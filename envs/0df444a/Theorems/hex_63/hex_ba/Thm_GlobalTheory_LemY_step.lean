-- Prove2me | Theorems.hex_63.hex_ba.Thm_GlobalTheory_LemY_step
-- name    : GlobalTheory.LemY.step
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:45:10.116407+00:00
-- url     : https://prove2.me/theorems/63ba79df-f113-4305-ad6c-460c371aabff
-- title:
--   Lem Y: step
-- statement:
--   The Lem Y construction uses the step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFrobeniusCharP.lean#L19-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MapFrobeniusCharP.lean#L19-L83

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierSystemIntegralStatement
import Definitions.hex_30.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapFrobeniusCharP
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

theorem GlobalTheory.LemY.step : ∀ (p : ℕ) [Fact p.Prime] (S K : Type) [CommRing S] [IsDomain S] [ValuationRing S] [CharP S p] [PerfectRing S p] [Field K] [Algebra S K] [IsFractionRing S K] [CharP K p] [PerfectRing K p] (d : ℕ) (U : Matrix (Fin d) (Fin d) (WittVector p S)) (Z : Fin d → WittVector p S) (Y : Fin d → WittVector p K), (∀ i, WittVector.frobenius (Y i) = (U.map (WittVector.map (algebraMap S K)) *ᵥ Y) i + WittVector.map (algebraMap S K) (Z i)) → ∃ (B Z₁ : Fin d → WittVector p S) (Y₁ : Fin d → WittVector p K), (∀ i, Y i = WittVector.map (algebraMap S K) (B i) + (p : WittVector p K) * Y₁ i) ∧ ∀ i, WittVector.frobenius (Y₁ i) = (U.map (WittVector.map (algebraMap S K)) *ᵥ Y₁) i + WittVector.map (algebraMap S K) (Z₁ i) := by sorry
