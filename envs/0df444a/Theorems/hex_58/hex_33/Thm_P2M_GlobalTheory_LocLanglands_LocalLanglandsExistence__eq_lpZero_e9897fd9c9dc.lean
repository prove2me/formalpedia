-- Prove2me | Theorems.hex_58.hex_33.Thm_P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__eq_lpZero_e9897fd9c9dc
-- name    : P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__eq_lpZero_e9897fd9c9dc
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:17:31.677468+00:00
-- url     : https://prove2.me/theorems/58336bda-64bd-552a-aff4-1191af0c4038
-- title:
--   P2 M Global Theory Loc Langlands Local Langlands Existence  eq lp Zero e9897fd9c9dc: P2 M Global Theory Loc Langlands Local Langlands Existence  eq lp Zero e9897fd9c9dc
-- statement:
--   The P2 M Global Theory Loc Langlands Local Langlands Existence  eq lp Zero e9897fd9c9dc construction uses the P2 M Global Theory Loc Langlands Local Langlands Existence  eq lp Zero e9897fd9c9dc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsIrrWDLpZero.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsIrrWDLpZero.lean#L24-L27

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

theorem P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__eq_lpZero_e9897fd9c9dc {x : WD h} (hx : x.lpDim = 0) : x = WD.lpZero h := by sorry

alias «GlobalTheory».«LocLanglands».«LocalLanglandsExistence₂».«eq_lpZero» := P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__eq_lpZero_e9897fd9c9dc
