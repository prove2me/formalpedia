-- Prove2me | Theorems.hex_82.hex_17.Thm_GroundTheory_LocalField_charRep_apply
-- name    : GroundTheory.LocalField.charRep_apply
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:31:39.054573+00:00
-- url     : https://prove2.me/theorems/8217a2ac-e933-5098-97b3-f3317451b79f
-- title:
--   Local Field: char Rep apply
-- statement:
--   The Local Field construction uses the char Rep apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L85-L86

import Mathlib
import Definitions.hex_59.hex_2f.Def_GroundTheory_LocalFields_ArtinConductorInduced
import Definitions.hex_f3.hex_29.Def_GroundTheory_LocalFields_ConductorMatch
import Definitions.hex_99.hex_65.Def_GroundTheory_LocalFields_ArtinConductorAbelian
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
open GroundTheory GroundTheory.LocalField
open ValuativeRel Module Representation
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
variable {G : Type*} [Group G]

theorem GroundTheory.LocalField.charRep_apply (ψ : G →* ℂˣ) (g : G) (v : ℂ) : charRep ψ g v = (ψ g : ℂ) * v := by sorry

attribute [defeq] GroundTheory.LocalField.charRep_apply
