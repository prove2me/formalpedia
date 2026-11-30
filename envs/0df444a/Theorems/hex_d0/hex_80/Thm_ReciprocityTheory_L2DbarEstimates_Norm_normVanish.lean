-- Prove2me | Theorems.hex_d0.hex_80.Thm_ReciprocityTheory_L2DbarEstimates_Norm_normVanish
-- name    : ReciprocityTheory.L2DbarEstimates.Norm.normVanish
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-25T10:59:05.312731+00:00
-- url     : https://prove2.me/theorems/d080e34d-6652-4916-8ac8-b72d997a8767
-- title:
--   Norm: norm Vanish
-- statement:
--   The Norm construction uses the norm Vanish property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/SymmetricSections/NormVanishOfHoloSection.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/L2DbarEstimates/SymmetricSections/NormVanishOfHoloSection.lean#L18-L18

import Definitions.hex_e8.hex_61.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_NormVanishOfParts
import Definitions.hex_57.hex_50.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_RemovableFinset
import Definitions.hex_ca.hex_79.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_EsymmZero
import Definitions.hex_13.hex_80.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_LineFinite
import Definitions.hex_2e.hex_85.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_SymmGrowth
import Definitions.hex_2c.hex_5a.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_SymmVanish
import Definitions.hex_ca.hex_f8.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_SymmDiff
import Definitions.hex_24.hex_5d.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_Section
import Definitions.hex_94.hex_15.Def_ReciprocityTheory_L2DbarEstimates_SymmetricSections_NormVanishOfHoloSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Norm
universe u

theorem ReciprocityTheory.L2DbarEstimates.Norm.normVanish : normVanishStatement.{u} := by sorry
