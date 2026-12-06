-- Prove2me | Theorems.hex_b4.hex_f9.Thm_GroundTheory_Global_artinExponent_comp_restrictNormalHom
-- name    : GroundTheory.Global.artinExponent_comp_restrictNormalHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:26:20.266868+00:00
-- url     : https://prove2.me/theorems/b4f9bd49-67db-5f7c-95f0-8b6c79a66dcf
-- title:
--   Global: artin Exponent comp restrict Normal Hom
-- statement:
--   The Global construction uses the artin Exponent comp restrict Normal Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInflation.lean#L161-L177
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInflation.lean#L161-L177

import Mathlib
import Definitions.hex_a4.hex_80.Def_GroundTheory_GlobalFields_Artin_Conductor
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_53.hex_48.Def_GroundTheory_LocalFields_LowerIndexQuotient
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Theorems.hex_7d.hex_28.Thm_GroundTheory_Global_IsArithFrobAt_restrictNormalHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField GroundTheory.LocalField Module
open scoped GroundTheory.Global.SemiLocal Pointwise
open GroundTheory GroundTheory.Global
variable {K F L : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Field L]
  [NumberField L] [Algebra K F] [Algebra K L] [Algebra F L] [IsScalarTower K F L]
variable [IsGalois K F] [IsGalois K L]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

theorem GroundTheory.Global.artinExponent_comp_restrictNormalHom (v : HeightOneSpectrum (𝓞 K))
    (ρ : Representation ℂ Gal(F/K) V) :
    artinExponent v (ρ.comp (AlgEquiv.restrictNormalHom F : Gal(L/K) →* Gal(F/K))) =
      artinExponent v ρ := by sorry
