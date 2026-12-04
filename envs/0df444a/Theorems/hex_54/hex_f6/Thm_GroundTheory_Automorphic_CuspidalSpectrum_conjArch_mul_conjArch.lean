-- Prove2me | Theorems.hex_54.hex_f6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_conjArch_mul_conjArch
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.conjArch_mul_conjArch
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:21:13.456586+00:00
-- url     : https://prove2.me/theorems/54f68750-0fb5-5cdf-921c-4dc5ac9e6627
-- title:
--   Cuspidal Spectrum: conj Arch mul conj Arch
-- statement:
--   The Cuspidal Spectrum construction uses the conj Arch mul conj Arch property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsNormRconvLeSiegel.lean#L59-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/ExistsNormRconvLeSiegel.lean#L59-L70

import Mathlib
import Definitions.hex_ba.hex_e5.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_RconvDiff
import Definitions.hex_a6.hex_4e.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelConj
import Definitions.hex_a3.hex_86.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelCount
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
import Definitions.hex_fe.hex_84.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_ExistsNormRconvLeSiegel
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
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm RightCosetSpace
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "Γ₁" => rationalGLOne K n

theorem GroundTheory.Automorphic.CuspidalSpectrum.conjArch_mul_conjArch {r : ℕ} (x : AdelicGLn.AdelicGL K n) (P Q : UPos n r → 𝔸[K]) :
    conjArch K n x P * conjArch K n x Q = 0 := by sorry
