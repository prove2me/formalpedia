-- Prove2me | Theorems.hex_7c.hex_4b.Thm_P2M_GroundTheory_Global_charArtinConductor_comp_restrictNormalHom__6b7c341d3068
-- name    : P2M_GroundTheory_Global_charArtinConductor_comp_restrictNormalHom__6b7c341d3068
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:25:47.699843+00:00
-- url     : https://prove2.me/theorems/7c4bf49b-761c-5504-92fe-88044d34a03e
-- title:
--   P2 M Ground Theory Global char Artin Conductor comp restrict Normal Hom  6b7c341d3068: P2 M Ground Theory Global char Artin Conductor comp restrict Normal Hom  6b7c341d3068
-- statement:
--   The P2 M Ground Theory Global char Artin Conductor comp restrict Normal Hom  6b7c341d3068 construction uses the P2 M Ground Theory Global char Artin Conductor comp restrict Normal Hom  6b7c341d3068 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInflation.lean#L62-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorInflation.lean#L62-L88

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
variable {M : Type*} [Field M] [ValuativeRel M] [TopologicalSpace M] [IsNonarchimedeanLocalField M]
  [Algebra K M] [ValuativeExtension K M] [FiniteDimensional K M] [IsGalois K M] [Algebra M L]
  [IsScalarTower K M L]

theorem P2M_GroundTheory_Global_charArtinConductor_comp_restrictNormalHom__6b7c341d3068 (χ : (M ≃ₐ[K] M) → ℂ) :
    charArtinConductor K L (fun σ ↦ χ (AlgEquiv.restrictNormalHom M σ)) =
      charArtinConductor K M χ := by sorry

alias «GroundTheory».«Global».«charArtinConductor_comp_restrictNormalHom'» := P2M_GroundTheory_Global_charArtinConductor_comp_restrictNormalHom__6b7c341d3068
