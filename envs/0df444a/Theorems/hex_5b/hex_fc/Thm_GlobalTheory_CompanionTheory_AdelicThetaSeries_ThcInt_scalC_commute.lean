-- Prove2me | Theorems.hex_5b.hex_fc.Thm_GlobalTheory_CompanionTheory_AdelicThetaSeries_ThcInt_scalC_commute
-- name    : GlobalTheory.CompanionTheory.AdelicThetaSeries.ThcInt.scalC_commute
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T00:48:58.44195+00:00
-- url     : https://prove2.me/theorems/5bfc28dc-57e9-5748-9430-86125b2e04a2
-- title:
--   Thc Int: scal C commute
-- statement:
--   The Thc Int construction uses the scal C commute property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaCIntLtrSubThetaCConst.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ThetaCIntLtrSubThetaCConst.lean#L19-L23

import Mathlib
import Definitions.hex_c1.hex_da.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_HeisenbergTheta_HeisenbergThetaConstant_ThetaC
import Definitions.hex_5a.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaSubValueZeroRapidDecayStatement
import Definitions.hex_ab.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSummableMajorantLatticeSumStatement
import Definitions.hex_78.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaCIntLtrSubThetaCConst
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix MeasureTheory Filter Topology
open scoped NumberField.AdeleRing
open PositivityTheory.He2M1 GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix IdeleGroup PositivityTheory.RgEis
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AdelicThetaSeries
variable {k : Type} [Field k] [NumberField k] {ι : Type} [Fintype ι] [DecidableEq ι]
open GlobalTheory.CompanionTheory.AdelicThetaSeries.ThcInt

theorem GlobalTheory.CompanionTheory.AdelicThetaSeries.ThcInt.scalC_commute (a : IdeleGroup k) (A : GL ι 𝔸[k]) :
    (scalC a : GL ι 𝔸[k]) * A = A * scalC a := by sorry
