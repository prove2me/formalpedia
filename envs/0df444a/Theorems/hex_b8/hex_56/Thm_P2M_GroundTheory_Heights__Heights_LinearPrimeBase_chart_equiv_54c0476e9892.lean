-- Prove2me | Theorems.hex_b8.hex_56.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chart_equiv_54c0476e9892
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chart_equiv_54c0476e9892
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:42:31.85643+00:00
-- url     : https://prove2.me/theorems/b856f5d4-4765-4d35-ae70-2cc7154a0fb7
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Base chart equiv 54c0476e9892: P2 M Ground Theory Heights  Heights Linear Prime Base chart equiv 54c0476e9892
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Base chart equiv 54c0476e9892 construction uses the P2 M Ground Theory Heights  Heights Linear Prime Base chart equiv 54c0476e9892 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L43-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L43-L145

import Mathlib
import Definitions.hex_14.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLinear
import Definitions.hex_95.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PLinPrimeBase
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
open GroundTheory.Heights₂.Heights.LinearPrimeBase
variable {T : Type} [Fintype T] {k : Type} [Field k]

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chart_equiv_54c0476e9892 (α : T → k) (M : T → Fin 1 → k) (hα : Submodule.span ℤ (Set.range α) = ⊤)
    (c₁ c₂ : T) (h₁ : α c₁ ≠ 0) (h₂ : M c₂ 0 ≠ 0) (J : Ideal (MRing (stackedBlocks T)))
    (hJ₁ : graphFirst c₁ - 1 ∈ J) (hJ₂ : graphSecond c₂ - 1 ∈ J)
    (hJ : J ≤ Ideal.span {graphFirst c₁ - 1, graphSecond c₂ - 1}) :
    Nonempty ((MRing (stackedBlocks T) ⧸ (linPrime α M ⊔ J)) ≃+* k) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeBase».«chart_equiv» := P2M_GroundTheory_Heights__Heights_LinearPrimeBase_chart_equiv_54c0476e9892
