-- Prove2me | Theorems.hex_d0.hex_0e.Thm_GlobalTheory_K5_OnDVR_dvr_of_generators
-- name    : GlobalTheory.K5.OnDVR.dvr_of_generators
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T12:43:31.427568+00:00
-- url     : https://prove2.me/theorems/d00e489f-8405-4ff6-9c14-694372d113af
-- title:
--   On DVR: dvr of generators
-- statement:
--   The On DVR construction uses the dvr of generators property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L129-L226
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/IsDiscreteValuationRingCyclotomicTowerLevel.lean#L129-L226

import Mathlib
import Definitions.hex_6a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotCoboundaryConstantOne
import Definitions.hex_cd.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompletedLaurentIsDVRStatementStatement
import Definitions.hex_43.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBasisOnZetaPowMulQPowStatement
import Definitions.hex_ae.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingCyclotomicTowerLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.K5 GlobalTheory.K5.OnDVR
open Polynomial GlobalTheory.K5
variable (p : ℕ) [Fact p.Prime]

theorem GlobalTheory.K5.OnDVR.dvr_of_generators {R S F : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [CommRing S] [Algebra R S] [Module.Finite R S] [Field F] (ℓ m N : ℕ) [Fact ℓ.Prime]
    (hp : Irreducible (ℓ : R)) (hinj : Function.Injective (algebraMap R S)) (x y : S) (q : R)
    (hx : aeval x (cyclotomic (ℓ ^ (m + 1)) R) = 0) (hy : y ^ N = algebraMap R S q)
    (hgen : Algebra.adjoin R {x, y} = ⊤) (φ : R →+* F) (hφ : φ ℓ = 0) (hN : N ≠ 0)
    (hirr : Irreducible (X ^ N - C (φ q))) :
    ∃ _ : IsDomain S, IsDiscreteValuationRing S ∧ Irreducible (x - 1) := by sorry
