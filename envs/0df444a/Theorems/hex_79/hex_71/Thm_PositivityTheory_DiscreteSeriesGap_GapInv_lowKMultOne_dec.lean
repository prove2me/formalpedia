-- Prove2me | Theorems.hex_79.hex_71.Thm_PositivityTheory_DiscreteSeriesGap_GapInv_lowKMultOne_dec
-- name    : PositivityTheory.DiscreteSeriesGap.GapInv.lowKMultOne_dec
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T11:55:26.790178+00:00
-- url     : https://prove2.me/theorems/7971d524-7a85-5931-b84a-a26ffffc9c2a
-- title:
--   Gap Inv: low KMult One dec
-- statement:
--   The Gap Inv construction uses the low KMult One dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/DiscreteSeriesSU/GapInv.lean#L14-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/DiscreteSeriesSU/GapInv.lean#L14-L14

import Mathlib
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_40.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__DiscreteSeriesUpqUniqueOfClassification_2cc76c1c64bb9e36
import Definitions.hex_bc.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_DiscreteSeriesUpqUnique
import Definitions.hex_d2.hex_e3.Def_CompanionTheory_HarishChandraModules_LowKTypeMultiplicity_EigenspaceCyclicDensity_LowKTypeMultiplicityOneFock
import Definitions.hex_df.hex_74.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HCFiniteKMultiplicityGapped
import Definitions.hex_80.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FinalClosed
import Definitions.hex_17.hex_ab.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DiscreteSeriesSU_GapInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.DiscreteSeriesGap PositivityTheory.DiscreteSeriesGap.GapInv

theorem PositivityTheory.DiscreteSeriesGap.GapInv.lowKMultOne_dec : GlobalTheory.Dec.LowKMultOne := by sorry
