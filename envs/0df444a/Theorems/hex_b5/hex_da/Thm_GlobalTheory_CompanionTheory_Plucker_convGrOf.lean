-- Prove2me | Theorems.hex_b5.hex_da.Thm_GlobalTheory_CompanionTheory_Plucker_convGrOf
-- name    : GlobalTheory.CompanionTheory.Plucker.convGrOf
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-24T23:05:51.50446+00:00
-- url     : https://prove2.me/theorems/b5dab188-7286-488f-ad3d-aa5cf50f4425
-- title:
--   Plucker: conv Gr Of
-- statement:
--   The Plucker construction uses the conv Gr Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceGroupOfBlockDet.lean#L339-L372
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConvergenceGroupOfBlockDet.lean#L339-L372

import Definitions.hex_e3.hex_10.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinContinuation_ConvGrOf
import Definitions.hex_7c.hex_61.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_MulConjTransposeEqOneOfOrthonormal
import Definitions.hex_33.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConvergenceGroupOfBlockDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Plucker
open PositivityTheory.RgEis

theorem GlobalTheory.CompanionTheory.Plucker.convGrOf : BdetLaw → ExtLaw → ConvGrOf := by sorry
