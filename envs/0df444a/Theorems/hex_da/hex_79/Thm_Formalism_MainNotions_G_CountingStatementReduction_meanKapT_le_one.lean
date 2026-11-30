-- Prove2me | Theorems.hex_da.hex_79.Thm_Formalism_MainNotions_G_CountingStatementReduction_meanKapT_le_one
-- name    : Formalism.MainNotions.G.CountingStatementReduction.meanKapT_le_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:35:01.3973+00:00
-- url     : https://prove2.me/theorems/da791487-d8ce-54e5-8a17-2fd8d2450376
-- title:
--   Counting Statement Reduction: mean Kap T le one
-- statement:
--   The Counting Statement Reduction construction uses the mean Kap T le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2419-L2421
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L2419-L2421

import Definitions.hex_4f.hex_80.Def_Formalism_SharpRestriction_GrowthBounds_FlipOneThree
import Definitions.hex_dc.hex_bf.Def_Formalism_MahlerMeasure_CoarseLevelSlackInequalities
import Definitions.hex_5e.hex_ef.Def_Formalism_PolynomialDimension_FinalM
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_74.hex_b3.Def_Formalism_ThetaLogCoordinates_PartnerMeanCoordinates_LatticeTheoremEps28Valid
import Definitions.hex_6a.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_GLWeightTheory
import Definitions.hex_7c.hex_50.Def_Lemmata_GeneralBFactLeftBisForm_Imports
import Definitions.hex_35.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_CountingStatementReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.CountingStatementReduction
open Formalism.MainNotions.flipOneThree Formalism.MainNotions.G Finset
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.meanKapT_le_one (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst) (D : ℝ) : meanKapT C0 CE1 CE2 X D ≤ 1 := by sorry
