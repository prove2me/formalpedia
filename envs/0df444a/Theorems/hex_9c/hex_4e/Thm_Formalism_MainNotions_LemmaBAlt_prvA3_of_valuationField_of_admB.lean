-- Prove2me | Theorems.hex_9c.hex_4e.Thm_Formalism_MainNotions_LemmaBAlt_prvA3_of_valuationField_of_admB
-- name    : Formalism.MainNotions.LemmaBAlt.prvA3_of_valuationField_of_admB
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:23:01.154488+00:00
-- url     : https://prove2.me/theorems/9c4e0e6e-54e0-5d7f-8040-66c321dc39c6
-- title:
--   Lemma BAlt: prv A3 of valuation Field of adm B
-- statement:
--   The Lemma BAlt construction uses the prv A3 of valuation Field of adm B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L1072-L1072
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/FrobeniusPaths/ComponentsInFiltrationContractionSingle.lean#L1072-L1072

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt

theorem Formalism.MainNotions.LemmaBAlt.prvA3_of_valuationField_of_admB (D : Formalism.BasicNotions.D7) (hV : ValuationLemmaField D) (hB : AdmB D) : DefiniteRankOne D := by sorry
