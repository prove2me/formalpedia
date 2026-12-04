-- Prove2me | Theorems.hex_d3.hex_d6.Thm_GlobalTheory_CompanionTheory_SqIntFD_sqIntAt
-- name    : GlobalTheory.CompanionTheory.SqIntFD.sqIntAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T02:48:52.587066+00:00
-- url     : https://prove2.me/theorems/d3d699e6-4d50-59c8-8b57-28bbdea29a57
-- title:
--   Sq Int FD: sq Int At
-- statement:
--   The Sq Int FD construction uses the sq Int At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SqIntAt.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SqIntAt.lean#L13-L20

import Mathlib
import Definitions.hex_e9.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_SquareIntegrableAtPlace_SqIntAt
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_d6.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SqIntAt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.AutomorphicL2Unitary PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.FD
open scoped GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SqIntFD

theorem GlobalTheory.CompanionTheory.SqIntFD.sqIntAt : PositivityTheory.Rg.BcB.SpectralAccumulation.FD.SqIntAt := by sorry
