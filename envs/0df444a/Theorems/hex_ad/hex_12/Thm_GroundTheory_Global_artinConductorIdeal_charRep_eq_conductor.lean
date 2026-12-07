-- Prove2me | Theorems.hex_ad.hex_12.Thm_GroundTheory_Global_artinConductorIdeal_charRep_eq_conductor
-- name    : GroundTheory.Global.artinConductorIdeal_charRep_eq_conductor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:51:45.649575+00:00
-- url     : https://prove2.me/theorems/ad121552-3002-5170-9b02-08fb8f7f343a
-- title:
--   Global: artin Conductor Ideal char Rep eq conductor
-- statement:
--   The Global construction uses the artin Conductor Ideal char Rep eq conductor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorOneDim.lean#L117-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/ConductorOneDim.lean#L117-L120

import Mathlib
import Definitions.hex_66.hex_43.Def_GroundTheory_GlobalFields_Artin_ConductorInflation
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
import Definitions.hex_bc.hex_25.Def_GroundTheory_LocalFields_ArtinConductorMax
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_ea.hex_02.Def_GroundTheory_GlobalFields_Artin_ConductorOneDim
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
open IdeleGroup
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (χ : Gal(L/K) →* ℂˣ)

theorem GroundTheory.Global.artinConductorIdeal_charRep_eq_conductor :
    artinConductorIdeal (charRep χ) = (heckeCharacterOfChar χ).conductor := by sorry
