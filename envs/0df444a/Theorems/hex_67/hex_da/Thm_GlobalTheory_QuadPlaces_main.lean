-- Prove2me | Theorems.hex_67.hex_da.Thm_GlobalTheory_QuadPlaces_main
-- name    : GlobalTheory.QuadPlaces.main
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T14:11:41.710055+00:00
-- url     : https://prove2.me/theorems/67dabbf6-4ac2-52d3-9f95-510c9f4c2ef7
-- title:
--   Quad Places: main
-- statement:
--   The Quad Places construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOfAbsNormEqSq.lean#L38-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EqOfAbsNormEqSq.lean#L38-L48

import Mathlib
import Definitions.hex_d1.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousConjFin
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_51.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOfAbsNormEqSq
import Theorems.hex_cf.hex_f9.Thm_GlobalTheory_LocalNormBound_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.QuadPlaces

theorem GlobalTheory.QuadPlaces.main : ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M], Module.finrank K M = 2 → ∀ (s : M ≃ₐ[K] M), s ≠ 1 → ∀ w : HeightOneSpectrum (𝓞 M), (∀ w' : HeightOneSpectrum (𝓞 M), w'.under (𝓞 K) = w.under (𝓞 K) → w' = w ∨ w' = GlobalTheory.CuspRep.conjSrc (s : M ≃+* M) w) ∧ (GlobalTheory.CuspRep.conjSrc (s : M ≃+* M) w).under (𝓞 K) = w.under (𝓞 K) ∧ GlobalTheory.CuspRep.conjSrc ((1 : M ≃ₐ[K] M) : M ≃+* M) w = w ∧ (Ideal.absNorm w.asIdeal = Ideal.absNorm (w.under (𝓞 K)).asIdeal ^ 2 → GlobalTheory.CuspRep.conjSrc (s : M ≃+* M) w = w) := by sorry
