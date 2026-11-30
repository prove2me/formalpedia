-- Prove2me | Theorems.hex_84.hex_a4.Thm_GroundTheory_LocalField_character_charRep
-- name    : GroundTheory.LocalField.character_charRep
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:31:25.510607+00:00
-- url     : https://prove2.me/theorems/84a4c15c-e353-51be-83ae-f241a4b84cb3
-- title:
--   Local Field: character char Rep
-- statement:
--   The Local Field construction uses the character char Rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L88-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/ArtinConductorAbelian.lean#L88-L93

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

theorem GroundTheory.LocalField.character_charRep (ψ : G →* ℂˣ) (g : G) : (charRep ψ).character g = ψ g := by sorry
