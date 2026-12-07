-- Prove2me | Theorems.hex_8a.hex_a7.Thm_GroundTheory_Global_coe_toCircleHom
-- name    : GroundTheory.Global.coe_toCircleHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:44.411646+00:00
-- url     : https://prove2.me/theorems/8aa7d647-6776-5f68-b21c-07c43383bb3a
-- title:
--   Global: coe to Circle Hom
-- statement:
--   The Global construction uses the coe to Circle Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDim.lean#L32-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/OneDim.lean#L32-L33

import Mathlib
import Definitions.hex_5d.hex_d6.Def_GroundTheory_GlobalFields_GlobalReciprocity_General
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_fb.hex_69.Def_GroundTheory_GlobalFields_Artin_InflationTower
import Definitions.hex_8b.hex_23.Def_GroundTheory_GlobalFields_Artin_OneDim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField IntermediateField WithZero
noncomputable section
variable {G : Type*} [Group G] [Finite G]

theorem GroundTheory.Global.coe_toCircleHom (χ : G →* ℂˣ) (g : G) : (toCircleHom χ g : ℂ) = χ g := by sorry

attribute [defeq] GroundTheory.Global.coe_toCircleHom
