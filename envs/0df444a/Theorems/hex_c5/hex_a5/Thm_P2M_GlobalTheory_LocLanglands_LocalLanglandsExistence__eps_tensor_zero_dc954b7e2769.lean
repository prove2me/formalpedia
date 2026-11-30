-- Prove2me | Theorems.hex_c5.hex_a5.Thm_P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__eps_tensor_zero_dc954b7e2769
-- name    : P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__eps_tensor_zero_dc954b7e2769
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:20:56.12371+00:00
-- url     : https://prove2.me/theorems/c5a5262e-1396-554c-976a-a2286b49832e
-- title:
--   P2 M Global Theory Loc Langlands Local Langlands Existence  eps tensor zero dc954b7e2769: P2 M Global Theory Loc Langlands Local Langlands Existence  eps tensor zero dc954b7e2769
-- statement:
--   The P2 M Global Theory Loc Langlands Local Langlands Existence  eps tensor zero dc954b7e2769 construction uses the P2 M Global Theory Loc Langlands Local Langlands Existence  eps tensor zero dc954b7e2769 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsIrrWDLpZero.lean#L37-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/NotIsIrrWDLpZero.lean#L37-L51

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

theorem P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__eps_tensor_zero_dc954b7e2769 {ε : EpsFamily A} (hε : IsDeligneEps ε) (ψ : AddChar (w.adicCompletion E) Circle)
    (hψ : Continuous ψ) (hψ' : ψ ≠ 1) (x y : WD h) (hy : y.lpDim = 0) : ε E w h ψ (x.lpChar y) = 1 := by sorry

alias «GlobalTheory».«LocLanglands».«LocalLanglandsExistence₂».«eps_tensor_zero» := P2M_GlobalTheory_LocLanglands_LocalLanglandsExistence__eps_tensor_zero_dc954b7e2769
