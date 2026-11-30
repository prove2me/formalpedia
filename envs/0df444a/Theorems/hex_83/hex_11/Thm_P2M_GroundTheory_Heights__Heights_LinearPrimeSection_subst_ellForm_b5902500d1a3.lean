-- Prove2me | Theorems.hex_83.hex_11.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_ellForm_b5902500d1a3
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_ellForm_b5902500d1a3
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T10:41:28.32781+00:00
-- url     : https://prove2.me/theorems/8311524c-8f12-5990-b210-bf329f3e22e0
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Section subst ell Form b5902500d1a3: P2 M Ground Theory Heights  Heights Linear Prime Section subst ell Form b5902500d1a3
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Section subst ell Form b5902500d1a3 construction uses the P2 M Ground Theory Heights  Heights Linear Prime Section subst ell Form b5902500d1a3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L54-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeCut.lean#L54-L82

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
omit [Fintype T]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_ellForm_b5902500d1a3 {n : ℕ} (M : T → Fin (n + 2) → k) (c : T) (j₀ : Fin (n + 2)) (h : M c j₀ ≠ 0) :
    ∀ f, f - liftBack j₀ (subst M c j₀ f) ∈ Ideal.span {ellForm M c} := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeSection».«subst_ellForm» := P2M_GroundTheory_Heights__Heights_LinearPrimeSection_subst_ellForm_b5902500d1a3
