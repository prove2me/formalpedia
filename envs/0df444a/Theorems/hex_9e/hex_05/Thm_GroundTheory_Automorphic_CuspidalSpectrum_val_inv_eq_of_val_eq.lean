-- Prove2me | Theorems.hex_9e.hex_05.Thm_GroundTheory_Automorphic_CuspidalSpectrum_val_inv_eq_of_val_eq
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.val_inv_eq_of_val_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:32.81905+00:00
-- url     : https://prove2.me/theorems/9e05d612-489b-57f5-90ec-c20855df3131
-- title:
--   Cuspidal Spectrum: val inv eq of val eq
-- statement:
--   The Cuspidal Spectrum construction uses the val inv eq of val eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L74-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/DiffBound.lean#L74-L79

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

theorem GroundTheory.Automorphic.CuspidalSpectrum.val_inv_eq_of_val_eq {C : ArchUnits K n} {W : ArchMatrix K n} (hW : W * W = 0)
    (hC : (C : ArchMatrix K n) = 1 + W) : ((C⁻¹ : ArchUnits K n) : ArchMatrix K n) = 1 - W := by sorry
