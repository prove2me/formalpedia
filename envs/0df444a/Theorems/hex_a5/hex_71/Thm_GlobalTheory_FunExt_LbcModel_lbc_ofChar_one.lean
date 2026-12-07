-- Prove2me | Theorems.hex_a5.hex_71.Thm_GlobalTheory_FunExt_LbcModel_lbc_ofChar_one
-- name    : GlobalTheory.FunExt.LbcModel.lbc_ofChar_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:49:34.717179+00:00
-- url     : https://prove2.me/theorems/a57151b9-cb6d-5531-9ab9-71d108f8557a
-- title:
--   Lbc Model: lbc of Char one
-- statement:
--   The Lbc Model construction uses the lbc of Char one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LbcOfCharOne.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/LbcOfCharOne.lean#L18-L27

import Mathlib
import Definitions.hex_97.hex_65.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Lbc
import Definitions.hex_3f.hex_78.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ScholzeFunctorialExtension_56a0addf0875c7a1
import Definitions.hex_9e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LbcOfCharOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
open NumberField IsDedekindDomain ValuativeRel
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.FunExt GlobalTheory.FunExt.LbcModel
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}

theorem GlobalTheory.FunExt.LbcModel.lbc_ofChar_one (f : v.adicCompletion K →+* u.adicCompletion L) (hf : Continuous f)
    (hK : ∀ z : K, f (algebraMap K _ z) = algebraMap L _ (algebraMap K L z))
    (hd : letI : Algebra (v.adicCompletion K) (u.adicCompletion L) := f.toAlgebra
      0 < Module.finrank (v.adicCompletion K) (u.adicCompletion L)) :
    lbc K L v u (IrrGL.ofChar (1 : (v.adicCompletion K)ˣ →* ℂˣ) isSmoothChar_one)
      (IrrGL.ofChar (1 : (u.adicCompletion L)ˣ →* ℂˣ) isSmoothChar_one) := by sorry
