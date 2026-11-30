-- Prove2me | Theorems.hex_9b.hex_08.Thm_Formalism_MainNotions_G_CountingStatementReduction_eps_eq
-- name    : Formalism.MainNotions.G.CountingStatementReduction.eps_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T23:50:25.603548+00:00
-- url     : https://prove2.me/theorems/9b08d593-04e4-50ec-83f3-3c0487abe3c0
-- title:
--   Counting Statement Reduction: eps eq
-- statement:
--   The Counting Statement Reduction construction uses the eps eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L15-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/CountingStatementReduction.lean#L15-L17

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
open Formalism.MainNotions.flipOneThree Formalism.GM Formalism.GM.M Formalism.InvariantFactorPaths.PW Formalism.InvariantFactorPaths.L4 Finset
attribute [local semireducible] uS

theorem Formalism.MainNotions.G.CountingStatementReduction.eps_eq (X : InstM) (i : Fin X.T.t) :
    X.eps i = Formalism.CountingSumsFrames.epsSeg (X.T.S (X.LL.setTies X.T X.top) i : ℝ) (X.Yl i) (Formalism.CountingSumsFrames.kapSeg X.p X.a X.r X.s)
      (Formalism.CountingSumsFrames.lgSeg X.p X.a X.r) X.E := by sorry
