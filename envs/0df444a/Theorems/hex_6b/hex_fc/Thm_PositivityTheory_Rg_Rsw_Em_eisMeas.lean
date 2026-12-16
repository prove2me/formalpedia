-- Prove2me | Theorems.hex_6b.hex_fc.Thm_PositivityTheory_Rg_Rsw_Em_eisMeas
-- name    : PositivityTheory.Rg.Rsw.Em.eisMeas
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T14:47:53.611678+00:00
-- url     : https://prove2.me/theorems/6bfcead6-069e-59f1-8109-021c269170cc
-- title:
--   Em: eis Meas
-- statement:
--   The Em construction uses the eis Meas property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/HermitianCellMeasures/EisMeasTop.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/RegularisedSiegelWeil/HermitianCellMeasures/EisMeasTop.lean#L15-L21

import Definitions.hex_99.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EmDefs
import Definitions.hex_2a.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralLeOfMinor
import Definitions.hex_9a.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TopX
import Definitions.hex_af.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMulLeftFin
import Definitions.hex_04.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapEqOne
import Definitions.hex_5b.hex_72.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableRight
import Definitions.hex_4c.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermScaleMain
import Definitions.hex_f6.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrbEx
import Definitions.hex_7b.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisMeas
import Definitions.hex_17.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_EisMeasTop
import Theorems.hex_1a.hex_67.Thm_GlobalTheory_CompanionTheory_EisE_eisMeas

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.Em
open PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L

theorem PositivityTheory.Rg.Rsw.Em.eisMeas : IdemEx → BumpEx → Major → FixW → FixTh → ThProd → MuCell → FibEx → RCell → PosExt → ApproxId → EisMeas := by sorry
