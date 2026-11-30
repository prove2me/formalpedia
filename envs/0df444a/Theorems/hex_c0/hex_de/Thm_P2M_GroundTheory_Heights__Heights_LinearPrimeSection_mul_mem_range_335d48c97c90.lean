-- Prove2me | Theorems.hex_c0.hex_de.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_mul_mem_range_335d48c97c90
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeSection_mul_mem_range_335d48c97c90
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:28.369397+00:00
-- url     : https://prove2.me/theorems/c0deba78-b8ef-540b-a3ba-0de00529a300
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Section mul mem range 335d48c97c90: P2 M Ground Theory Heights  Heights Linear Prime Section mul mem range 335d48c97c90
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Section mul mem range 335d48c97c90 construction uses the P2 M Ground Theory Heights  Heights Linear Prime Section mul mem range 335d48c97c90 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L137-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L137-L185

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

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeSection_mul_mem_range_335d48c97c90 {m : ℕ} (α : T → k) (M : T → Fin m → k) (hα : Submodule.span ℤ (Set.range α) = ⊤)
    (hM : LinFormsIndep M) (q : MvPolynomial (Option (Fin m)) k) :
    ∃ N : ℕ, ∀ x : k, C x * X none ^ (N + 1) * q ∈ (linPointMap α M).range := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeSection».«mul_mem_range» := P2M_GroundTheory_Heights__Heights_LinearPrimeSection_mul_mem_range_335d48c97c90
