-- Prove2me | Theorems.hex_63.hex_f5.Thm_GlobalTheory_T_artin_schreier_system_integral
-- name    : GlobalTheory.T.artin_schreier_system_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:24:52.797808+00:00
-- url     : https://prove2.me/theorems/63f5e0ad-a8e3-504b-a031-43a451acc36b
-- title:
--   T: artin schreier system integral
-- statement:
--   The T construction uses the artin schreier system integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArtinSchreierSystemIntegralStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArtinSchreierSystemIntegralStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierSystemIntegral
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_8e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierSystemIntegralStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.artin_schreier_system_integral : ∀ (p : ℕ) [Fact p.Prime] (S K : Type) [CommRing S] [IsDomain S] [ValuationRing S] [Field K] [Algebra S K] [IsFractionRing S K] (d : ℕ) (U : Matrix (Fin d) (Fin d) S) (z : Fin d → S) (y : Fin d → K), (∀ i, y i ^ p = (U.map (algebraMap S K) *ᵥ y) i + algebraMap S K (z i)) → ∀ i, y i ∈ (algebraMap S K).range := by sorry
