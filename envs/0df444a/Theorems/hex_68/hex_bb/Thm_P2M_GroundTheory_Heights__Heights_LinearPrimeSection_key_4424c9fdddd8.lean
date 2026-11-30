-- Prove2me | Theorems.hex_68.hex_bb.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_key_4424c9fdddd8
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeSection_key_4424c9fdddd8
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:50.115154+00:00
-- url     : https://prove2.me/theorems/68bbf064-9004-574b-8f02-f42151411d0a
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Section key 4424c9fdddd8: P2 M Ground Theory Heights  Heights Linear Prime Section key 4424c9fdddd8
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Section key 4424c9fdddd8 construction uses the P2 M Ground Theory Heights  Heights Linear Prime Section key 4424c9fdddd8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L187-L200
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L187-L200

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

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeSection_key_4424c9fdddd8 {n : ℕ} (α : T → k) (M : T → Fin (n + 2) → k) (hα : Submodule.span ℤ (Set.range α) = ⊤)
    (hM : LinFormsIndep M) (c : T) (j₀ : Fin (n + 2)) (h : M c j₀ ≠ 0) (s : T)
    (g : MRing (stackedBlocks T)) (hg : g ∈ linPrime α (cutForms M c j₀)) :
    ∃ (N : ℕ) (h' : MRing (stackedBlocks T)), graphFirst s ^ N * g - graphSecond c * h' ∈ linPrime α M := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeSection».«key» := P2M_GroundTheory_Heights__Heights_LinearPrimeSection_key_4424c9fdddd8
