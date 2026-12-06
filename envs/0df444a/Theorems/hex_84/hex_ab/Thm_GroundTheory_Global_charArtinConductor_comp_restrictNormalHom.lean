-- Prove2me | Theorems.hex_84.hex_ab.Thm_GroundTheory_Global_charArtinConductor_comp_restrictNormalHom
-- name    : GroundTheory.Global.charArtinConductor_comp_restrictNormalHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:26:20.029664+00:00
-- url     : https://prove2.me/theorems/84abc404-9ed6-5423-a3b9-8e9c89055da7
-- title:
--   Global: char Artin Conductor comp restrict Normal Hom
-- statement:
--   The Global construction uses the char Artin Conductor comp restrict Normal Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInflation.lean#L21-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInflation.lean#L21-L56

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
variable {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]

theorem GroundTheory.Global.charArtinConductor_comp_restrictNormalHom (E : IntermediateField K L) [Normal K E]
    [IsGalois K E] (χ : (E ≃ₐ[K] E) → ℂ) :
    charArtinConductor K L (fun σ ↦ χ (AlgEquiv.restrictNormalHom E σ)) =
      charArtinConductor K E χ := by sorry
