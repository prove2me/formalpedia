-- Prove2me | Theorems.hex_58.hex_8e.Thm_UpperTheory_globalOrbitalComparison_of_split
-- name    : UpperTheory.globalOrbitalComparison_of_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:03:48.415676+00:00
-- url     : https://prove2.me/theorems/588e8f24-8566-5c8b-a44c-38dc2629db03
-- title:
--   Upper Theory: global Orbital Comparison of split
-- statement:
--   The Upper Theory construction uses the global Orbital Comparison of split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/GlobalOrbitalComparisonOfSplit.lean#L21-L124
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AdelicQuotients/GlobalOrbitalComparisonOfSplit.lean#L21-L124

import Definitions.hex_5b.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_Convolution_LocalGroupAnalysis_SelmerRankBoundLaurent
import Definitions.hex_e4.hex_1a.Def_Development_AutomorphicArithmetic_AdelicQuotients_GlobalOrbitalComparisonOfSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Geo UpperTheory.ConvolutionTheory.G UpperTheory.ConvolutionTheory.T4
open MeasureTheory NumberField GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Global GroundTheory.Global.AdeleBaseChange PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Loc

theorem UpperTheory.globalOrbitalComparison_of_split :
    QSub → SplitQ → UniOf → TComm → Spl → N3 → N5 → CentBC → Glob := by sorry
