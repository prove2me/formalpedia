-- Prove2me | Theorems.hex_88.hex_aa.Thm_Formalism_MainNotions_G_GLWeightTheory_denominator_lemma_without_projector
-- name    : Formalism.MainNotions.G.GLWeightTheory.denominator_lemma_without_projector
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:34:09.533184+00:00
-- url     : https://prove2.me/theorems/88aaa370-3179-58b4-b554-9d226691cc0e
-- title:
--   GLWeight Theory: denominator lemma without projector
-- statement:
--   The GLWeight Theory construction uses the denominator lemma without projector property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DenominatorLemmaWithoutProjector.lean#L75-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/RootWeights/DenominatorLemmaWithoutProjector.lean#L75-L81

import Definitions.hex_16.hex_20.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_InvariantProjectionDenominatorBound
import Definitions.hex_5c.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CommutatorTripleProductLeibniz
import Definitions.hex_5f.hex_27.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_CasimirPowerScaledInsertDividedPower
import Definitions.hex_52.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_WeightDifferenceLeEllOfRep
import Definitions.hex_28.hex_58.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DenominatorLemmaWithoutProjector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory
open Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees

theorem Formalism.MainNotions.G.GLWeightTheory.denominator_lemma_without_projector (D : Formalism.BasicNotions.D7) (h2 : adm2 D) : InvariantProjectionDenominator := by sorry
