-- Prove2me | Theorems.hex_7c.hex_f7.Thm_GlobalTheory_CompanionTheory_PosNormFD_posNorm
-- name    : GlobalTheory.CompanionTheory.PosNormFD.posNorm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T02:51:49.440486+00:00
-- url     : https://prove2.me/theorems/7cf71c82-c108-5472-972d-57dc292a553c
-- title:
--   Pos Norm FD: pos Norm
-- statement:
--   The Pos Norm FD construction uses the pos Norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PosNorm.lean#L11-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PosNorm.lean#L11-L35

import Definitions.hex_e9.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_SquareIntegrableAtPlace_SqIntAt
import Definitions.hex_25.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFormGLContinuous
import Definitions.hex_03.hex_25.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLLocalComponentIsUnitaris
import Definitions.hex_5c.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PosNorm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.FD
open scoped Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PosNormFD

theorem GlobalTheory.CompanionTheory.PosNormFD.posNorm : PositivityTheory.Rg.BcB.SpectralAccumulation.FD.PosNorm := by sorry
