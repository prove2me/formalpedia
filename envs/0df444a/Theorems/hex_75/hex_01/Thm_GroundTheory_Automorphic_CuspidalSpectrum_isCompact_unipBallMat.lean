-- Prove2me | Theorems.hex_75.hex_01.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isCompact_unipBallMat
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.isCompact_unipBallMat
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T22:53:48.044494+00:00
-- url     : https://prove2.me/theorems/75014f46-a64e-57f3-a39a-e7d050cd9655
-- title:
--   Cuspidal Spectrum: is Compact unip Ball Mat
-- statement:
--   The Cuspidal Spectrum construction uses the is Compact unip Ball Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L23-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L23-L29

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_0d.hex_ee.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_MixedDifference
import Definitions.hex_0b.hex_8d.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DiffBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter Topology Function
open NumberField IsDedekindDomain
open scoped ENNReal Pointwise NumberField.AdeleRing
open GroundTheory GroundTheory.Automorphic
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.CuspidalSpectrum.isCompact_unipBallMat (R : ℝ) : IsCompact (unipBallMat (K := K) (n := n) R) := by sorry
