-- Prove2me | Theorems.hex_4a.hex_61.Thm_P2M_GroundTheory_Global_Modulus_ext__7a6fea72745f
-- name    : P2M_GroundTheory_Global_Modulus_ext__7a6fea72745f
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:47:34.61077+00:00
-- url     : https://prove2.me/theorems/4a61e948-ad3b-5195-b86f-d124c917e5c0
-- title:
--   P2 M Ground Theory Global Modulus ext  7a6fea72745f: P2 M Ground Theory Global Modulus ext  7a6fea72745f
-- statement:
--   The P2 M Ground Theory Global Modulus ext  7a6fea72745f construction uses the P2 M Ground Theory Global Modulus ext  7a6fea72745f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/ConductorLocal.lean#L19-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/ClassFieldConsequences/ConductorLocal.lean#L19-L24

import Mathlib
import Definitions.hex_3b.hex_9e.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassField
import Definitions.hex_7a.hex_0d.Def_GroundTheory_GlobalFields_IdeleGroups_LocalConditionIndex
import Definitions.hex_23.hex_d0.Def_GroundTheory_GlobalFields_TateThesis_LocalConductor
import Definitions.hex_58.hex_a9.Def_GroundTheory_GlobalFields_TateThesis_ConductorIdeal
import Definitions.hex_51.hex_6c.Def_GroundTheory_GlobalFields_ClassFieldConsequences_ConductorLocal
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
open IsDedekindDomain NumberField IdeleGroup SemiLocal WithZero Function Topology Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open GroundTheory.Global.Modulus
omit [NumberField K]

theorem P2M_GroundTheory_Global_Modulus_ext__7a6fea72745f {𝔪 𝔫 : Modulus K} (hi : 𝔪.ideal = 𝔫.ideal) (hr : 𝔪.real = 𝔫.real) : 𝔪 = 𝔫 := by sorry

alias «GroundTheory».«Global».«Modulus».«ext'» := P2M_GroundTheory_Global_Modulus_ext__7a6fea72745f
