-- Prove2me | Theorems.hex_b7.hex_aa.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exists_natCast_mul_mem_of_mem_nhds
-- name    : GroundTheory.Automorphic.CuspidalSpectrum.exists_natCast_mul_mem_of_mem_nhds
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:18:03.242683+00:00
-- url     : https://prove2.me/theorems/b7aa987f-b916-57bf-b32a-730cefe93e44
-- title:
--   Cuspidal Spectrum: exists nat Cast mul mem of mem nhds
-- statement:
--   The Cuspidal Spectrum construction uses the exists nat Cast mul mem of mem nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L20-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/CuspidalDiscreteness/SiegelFinite.lean#L20-L70

import Mathlib
import Definitions.hex_04.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SmoothingFinite
import Definitions.hex_51.hex_89.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_SiegelFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open NumberField IsDedekindDomain
open scoped NumberField.AdeleRing Pointwise
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.CuspidalSpectrum
open Reduction AutomorphicForm
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
variable (K)

theorem GroundTheory.Automorphic.CuspidalSpectrum.exists_natCast_mul_mem_of_mem_nhds {W : Set (FiniteAdeleRing (𝓞 K) K)}
    (hW : W ∈ 𝓝 (0 : FiniteAdeleRing (𝓞 K) K)) :
    ∃ M : ℕ, 0 < M ∧ ∀ a ∈ GroundTheory.Global.integralFiniteAdeles (𝓞 K) K,
      (M : FiniteAdeleRing (𝓞 K) K) * a ∈ W := by sorry
