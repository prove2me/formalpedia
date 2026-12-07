-- Prove2me | Theorems.hex_8b.hex_5f.Thm_GlobalTheory_FunExt_LbcModel_feeds
-- name    : GlobalTheory.FunExt.LbcModel.feeds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:49:34.705557+00:00
-- url     : https://prove2.me/theorems/8b5fff57-97dc-50fc-98cc-4a59f10e5977
-- title:
--   Lbc Model: feeds
-- statement:
--   The Lbc Model construction uses the feeds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LbcOfCharOne.lean#L39-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LbcOfCharOne.lean#L39-L52

import Mathlib
import Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Lbc
import Definitions.hex_3f.hex_78.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ScholzeFunctorialExtension_56a0addf0875c7a1
import Definitions.hex_9e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LbcOfCharOne
import Theorems.hex_96.hex_c9.Thm_Formalism_L2_NG_AlgWt_Iso_refl
import Theorems.hex_75.hex_82.Thm_Formalism_L2_NG_IsoRep_refl
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FunExt GlobalTheory.FunExt.LbcModel
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}

theorem GlobalTheory.FunExt.LbcModel.feeds (hS : GlobalTheory.Published.ScholzeFunctorialExtension) : ∃ σ : SigFam,
    ∀ (K L Ω : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
      [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K L] [IsScalarTower K L Ω] (A : ValuationSubring Ω)
      (v : HeightOneSpectrum (𝓞 K)) (u : HeightOneSpectrum (𝓞 L)) (h : IsPlaceOver A v) (h' : IsPlaceOver A u)
      (x : IrrGL (v.adicCompletion K)) (X : IrrGL (u.adicCompletion L)), x.IsCusp → lbc K L v u x X →
      (∀ f : v.adicCompletion K →+* u.adicCompletion L,
        letI : Algebra (v.adicCompletion K) (u.adicCompletion L) := f.toAlgebra
        (Module.finrank (v.adicCompletion K) (u.adicCompletion L)).Prime ∧
          ∃ s : u.adicCompletion L ≃ₐ[v.adicCompletion K] u.adicCompletion L, s ≠ 1) →
      GlobalTheory.LocLanglands.WDRel (RingEquiv.refl Ω) (σ K Ω A v h x) (σ L Ω A u h' X) := by sorry
