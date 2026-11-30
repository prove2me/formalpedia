-- Prove2me | Theorems.hex_ac.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_C_mul_u_mem_08dbcb2bac0f
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeSection_C_mul_u_mem_08dbcb2bac0f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:48.374586+00:00
-- url     : https://prove2.me/theorems/ac0e2600-639a-5655-be3f-2a27c7e8ba1d
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Section C mul u mem 08dbcb2bac0f: P2 M Ground Theory Heights  Heights Linear Prime Section C mul u mem 08dbcb2bac0f
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Section C mul u mem 08dbcb2bac0f construction uses the P2 M Ground Theory Heights  Heights Linear Prime Section C mul u mem 08dbcb2bac0f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L89-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L89-L98

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_d1.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeCut
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.LinearPrimeSection
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeSection_C_mul_u_mem_08dbcb2bac0f {m : ℕ} (α : T → k) (M : T → Fin m → k) (hα : Submodule.span ℤ (Set.range α) = ⊤) (x : k) :
    C x * X none ∈ (linPointMap α M).range := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeSection».«C_mul_u_mem» := P2M_GroundTheory_Heights__Heights_LinearPrimeSection_C_mul_u_mem_08dbcb2bac0f
