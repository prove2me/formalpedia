-- Prove2me | Theorems.hex_5d.hex_11.Thm_GlobalTheory_frobenius_affine_integral
-- name    : GlobalTheory.frobenius_affine_integral
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:26:50.901177+00:00
-- url     : https://prove2.me/theorems/5d11d8e5-fcbe-44b1-b050-cf833de3df9b
-- title:
--   Global Theory: frobenius affine integral
-- statement:
--   The Global Theory construction uses the frobenius affine integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArtinSchreierSystemIntegral.lean#L7-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ArtinSchreierSystemIntegral.lean#L7-L40

import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_8c.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierSystemIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
open GlobalTheory

theorem GlobalTheory.frobenius_affine_integral (p : ℕ) [Fact p.Prime] (S K : Type) [CommRing S] [IsDomain S]
    [ValuationRing S] [Field K] [Algebra S K] [IsFractionRing S K] (d : ℕ)
    (U : Matrix (Fin d) (Fin d) S) (z : Fin d → S) (y : Fin d → K)
    (h : ∀ i, y i ^ p = (U.map (algebraMap S K) *ᵥ y) i + algebraMap S K (z i)) :
    ∀ i, y i ∈ (algebraMap S K).range := by sorry
