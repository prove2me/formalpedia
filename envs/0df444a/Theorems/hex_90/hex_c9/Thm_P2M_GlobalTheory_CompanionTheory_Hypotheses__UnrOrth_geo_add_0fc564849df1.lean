-- Prove2me | Theorems.hex_90.hex_c9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_add_0fc564849df1
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_add_0fc564849df1
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:30:58.081997+00:00
-- url     : https://prove2.me/theorems/90c9bcef-a7a0-5c0e-836a-08d86d12d656
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo add 0fc564849df1: P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo add 0fc564849df1
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo add 0fc564849df1 construction uses the P2 M Global Theory Companion Theory Hypotheses  Unr Orth geo add 0fc564849df1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/ContinuousCompOfIsOpenKer.lean#L25-L27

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

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_add_0fc564849df1 (f : Module.End R M) (m : M) (a b : ℕ) :
    geo f m (a + b) = geo f m a + (f ^ a) (geo f m b) := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«UnrOrth».«geo_add» := P2M_GlobalTheory_CompanionTheory_Hypotheses__UnrOrth_geo_add_0fc564849df1
