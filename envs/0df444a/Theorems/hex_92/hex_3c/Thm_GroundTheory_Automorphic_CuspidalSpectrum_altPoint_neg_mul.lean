-- Prove2me | Theorems.hex_92.hex_3c.Thm_GroundTheory_Automorphic_CuspidalSpectrum_altPoint_neg_mul
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.altPoint_neg_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:17:46.644965+00:00
-- url     : https://prove2.me/theorems/923cb1b5-c2b1-538d-a1d9-e4a97ef97157
-- title:
--   Cuspidal Spectrum: alt Point neg mul
-- statement:
--   The Cuspidal Spectrum construction uses the alt Point neg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L67-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L67-L72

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.altPoint_neg_mul {k : ℕ} (Y : Fin k → ArchMatrix K n) (a : ArchMatrix K n)
    (ε : Fin k → Bool) : altPoint (fun i => -(Y i * a)) ε = -(altPoint Y ε * a) := by sorry
