-- Prove2me | Theorems.hex_d9.hex_2c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_isCompact_unipBall
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.isCompact_unipBall
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:06:01.904686+00:00
-- url     : https://prove2.me/theorems/d92c02e5-87e6-529a-9c1c-10230afbeec4
-- title:
--   Cuspidal Spectrum: is Compact unip Ball
-- statement:
--   The Cuspidal Spectrum construction uses the is Compact unip Ball property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L45-L47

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.isCompact_unipBall (R : ℝ) : IsCompact (unipBall (K := K) (n := n) R) := by sorry
