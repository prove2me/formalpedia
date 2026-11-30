-- Prove2me | Theorems.hex_58.hex_7b.Thm_Formalism_MainNotions_ColumnSystems_Pf_restLift_of
-- name    : Formalism.MainNotions.ColumnSystems.Pf.restLift_of
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:13:52.151067+00:00
-- url     : https://prove2.me/theorems/587b252a-ea31-549d-bd86-261c40b2926d
-- title:
--   Pf: rest Lift of
-- statement:
--   The Pf construction uses the rest Lift of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FactorsOfPerturb.lean#L159-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/BinomialRatio/FactorsOfPerturb.lean#L159-L160

import Definitions.hex_8e.hex_5c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ExtendedStatementOfParts
import Definitions.hex_a4.hex_57.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationNonnegIffIntegral
import Definitions.hex_a5.hex_ab.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FactorsOfPerturb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G Formalism.MainNotions.G.GLWeightTheory

theorem Formalism.MainNotions.ColumnSystems.Pf.restLift_of (h : RestLiftVec) : RestLift := by sorry
