-- Prove2me | Theorems.hex_c5.hex_e3.Thm_GlobalTheory_CompanionTheory_GLUnimod_tv_mul
-- name    : GlobalTheory.CompanionTheory.GLUnimod.tv_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:59:02.710325+00:00
-- url     : https://prove2.me/theorems/c5e33d1a-6cbd-5a93-94db-f8118be2096b
-- title:
--   GLUnimod: tv mul
-- statement:
--   The GLUnimod construction uses the tv mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralLinearGroupUnimodular.lean#L49-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeneralLinearGroupUnimodular.lean#L49-L52

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_01.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuotientIntegrationFormulaDiscreteSubgroupLeft
import Definitions.hex_57.hex_0e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneralLinearGroupUnimodular
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GLUnimod
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.GLUnimod.tv_mul {i j : Fin n} (hij : i ≠ j) (c : ℂ) : tv hij c * tv hij c = tv hij (2 * c) := by sorry
