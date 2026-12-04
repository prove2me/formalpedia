-- Prove2me | Theorems.hex_99.hex_95.Thm_GlobalTheory_SubstSub_coeff_subst_up_mem
-- name    : GlobalTheory.SubstSub.coeff_subst_up_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T23:28:24.422668+00:00
-- url     : https://prove2.me/theorems/9995dc56-c5cf-58e1-9f4b-a01538a3454c
-- title:
--   Subst Sub: coeff subst up mem
-- statement:
--   The Subst Sub construction uses the coeff subst up mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstMapToFractionsMemSubmodule.lean#L6-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CoeffSubstMapToFractionsMemSubmodule.lean#L6-L19

import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_c3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffSubstMapToFractionsMemSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open GlobalTheory GlobalTheory.SubstSub

theorem GlobalTheory.SubstSub.coeff_subst_up_mem : ∀ (B Q : Type) [CommRing B] [CommRing Q] [Algebra B Q] (σ τ : Type) [Fintype σ] (S : Submodule B Q) (f : MvPowerSeries σ Q) (u : σ → MvPowerSeries τ B), (∀ i, constantCoeff (u i) = 0) → (∀ α, coeff α f ∈ S) → ∀ β, coeff β (subst (up Q u) f) ∈ S := by sorry
