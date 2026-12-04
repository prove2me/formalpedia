-- Prove2me | Theorems.hex_a0.hex_31.Thm_GroundTheory_Automorphic_CuspidalSpectrum_truncInf_add_truncFin
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.truncInf_add_truncFin
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:07:25.803289+00:00
-- url     : https://prove2.me/theorems/a0312b7d-fd7a-5167-a1ff-d30cbd3a0404
-- title:
--   Cuspidal Spectrum: trunc Inf add trunc Fin
-- statement:
--   The Cuspidal Spectrum construction uses the trunc Inf add trunc Fin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusReduction.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/TorusReduction.lean#L28-L32

import Mathlib
import Definitions.hex_9e.hex_70.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsLintegralConstantTermL2SqLe
import Definitions.hex_a8.hex_d0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusDifference
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_f1.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_TorusReduction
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
local notation "Γ₁" => rationalGLOne K n

theorem GroundTheory.Automorphic.CuspidalSpectrum.truncInf_add_truncFin {r : ℕ} (s : UPos n r → 𝔸[K]) : truncInf s + truncFin s = s := by sorry
