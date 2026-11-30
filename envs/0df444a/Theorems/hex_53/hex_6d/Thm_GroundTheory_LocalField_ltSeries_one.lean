-- Prove2me | Theorems.hex_53.hex_6d.Thm_GroundTheory_LocalField_ltSeries_one
-- name    : GroundTheory.LocalField.ltSeries_one
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:54:11.680902+00:00
-- url     : https://prove2.me/theorems/536da5c3-7f5b-56c6-8034-78246ffaca17
-- title:
--   Local Field: lt Series one
-- statement:
--   The Local Field construction uses the lt Series one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/TwistedPoint.lean#L99-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LubinTateReciprocity/TwistedPoint.lean#L99-L100

import Mathlib
import Definitions.hex_b0.hex_6f.Def_GroundTheory_LocalFields_LubinTateReciprocity_RootEval
import Definitions.hex_01.hex_00.Def_GroundTheory_LocalFields_FormalGroups_OverUnramified
import Definitions.hex_91.hex_14.Def_GroundTheory_LocalFields_LubinTateTorsion
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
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
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open GroundTheory GroundTheory.LocalField
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {π : 𝒪[K]}
variable (hπ : Irreducible π)
variable (B : Type*) [CommRing B] [Algebra 𝒪[K] B]
variable {B}

theorem GroundTheory.LocalField.ltSeries_one : ltSeries hπ B 1 = X := by sorry
