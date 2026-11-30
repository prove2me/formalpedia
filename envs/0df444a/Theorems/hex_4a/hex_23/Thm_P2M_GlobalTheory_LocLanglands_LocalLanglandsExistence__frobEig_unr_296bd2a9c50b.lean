-- Prove2me | Theorems.hex_4a.hex_23.Thm_P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__frobEig_unr_296bd2a9c50b
-- name    : P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__frobEig_unr_296bd2a9c50b
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:21:04.277862+00:00
-- url     : https://prove2.me/theorems/4a23de12-52e8-5819-a70b-8e4f679961df
-- title:
--   P2 M Global Theory Loc Langlands Local Langlands Existence  frob Eig unr 296bd2a9c50b: P2 M Global Theory Loc Langlands Local Langlands Existence  frob Eig unr 296bd2a9c50b
-- statement:
--   The P2 M Global Theory Loc Langlands Local Langlands Existence  frob Eig unr 296bd2a9c50b construction uses the P2 M Global Theory Loc Langlands Local Langlands Existence  frob Eig unr 296bd2a9c50b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsIrrWDLpZero.lean#L77-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsIrrWDLpZero.lean#L77-L86

import Mathlib
import Definitions.hex_15.hex_a7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalLanglandsExists_8b8d22b5931339c7
import Definitions.hex_90.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsIrrWDLpZero_0c9cee1e39edfe19
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.Whittaker GlobalTheory.LocLanglands
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.LocLanglands GlobalTheory.LocLanglands.LocalLanglandsExistence₂
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}

theorem P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__frobEig_unr_296bd2a9c50b {rc : IrrGL (w.adicCompletion E) → WD h} (H : IsRecLit h rc) (c : ℂˣ)
    (hc : IsSmoothChar (SmGL.unrChar (w.adicCompletion E) c)) :
    (rc (.ofChar _ hc)).frobEig = {((c⁻¹ : ℂˣ) : ℂ)} := by sorry

alias «GlobalTheory».«LocLanglands».«LocalLanglandsExistence₂».«frobEig_unr» := P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__frobEig_unr_296bd2a9c50b
