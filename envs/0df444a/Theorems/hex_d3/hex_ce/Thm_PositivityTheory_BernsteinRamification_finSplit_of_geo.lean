-- Prove2me | Theorems.hex_d3.hex_ce.Thm_PositivityTheory_BernsteinRamification_finSplit_of_geo
-- name    : PositivityTheory.BernsteinRamification.finSplit_of_geo
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:21:02.982548+00:00
-- url     : https://prove2.me/theorems/d3ce8ddc-2f4a-5bab-93f2-7ce7594b82a0
-- title:
--   Bernstein Ramification: fin Split of geo
-- statement:
--   The Bernstein Ramification construction uses the fin Split of geo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/BernsteinNarrowness/RamifiedMultiplicityOneOfGeometricFiltration.lean#L35-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/BernsteinNarrowness/RamifiedMultiplicityOneOfGeometricFiltration.lean#L35-L36

import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_39.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Imports
import Definitions.hex_7a.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KCoinvOfNarrow
import Definitions.hex_fb.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SoCoinvOfNarrow
import Definitions.hex_cb.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalMultiplicityOneIrreducibleGL
import Definitions.hex_7a.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothCharOfCondLE
import Definitions.hex_bd.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinSplitOfNarrow
import Definitions.hex_e9.hex_d5.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinNarrowness_RamifiedMultiplicityOneOfGeometricFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL
open PositivityTheory PositivityTheory.BernsteinRamification

theorem PositivityTheory.BernsteinRamification.finSplit_of_geo (hG : GlobalTheory.Published.GeometricLemmaFiltration) : PositivityTheory.ThK.FinSplit := by sorry
