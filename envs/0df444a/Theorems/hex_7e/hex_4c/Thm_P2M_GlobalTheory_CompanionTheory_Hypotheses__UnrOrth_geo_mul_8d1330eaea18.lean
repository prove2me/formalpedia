-- Prove2me | Theorems.hex_7e.hex_4c.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_mul_8d1330eaea18
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_mul_8d1330eaea18
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:57:01.877411+00:00
-- url     : https://prove2.me/theorems/7e4c1438-8fec-5512-a320-aaa09279fa20
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo mul 8d1330eaea18: P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo mul 8d1330eaea18
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo mul 8d1330eaea18 construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo mul 8d1330eaea18 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L29-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L29-L35

import Mathlib
import Definitions.hex_e3.hex_55.Def_ReciprocityTheory_Hypotheses_GalCoh
import Definitions.hex_8b.hex_b2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ExistsCoprimePowOfMemIneKer_d346f247f6a3e155
import Definitions.hex_75.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardDualZmodModuleEqCard
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedDualEvalBidualApply
import Definitions.hex_ab.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousCompOfIsOpenKer
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.Gal Representation
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.UnrOrth
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_mul_8d1330eaea18 (f : Module.End R M) (m : M) {N : ℕ} (hN : f ^ N = 1) (a : ℕ) :
    geo f m (a * N) = a • geo f m N := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«geo_mul» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_mul_8d1330eaea18
