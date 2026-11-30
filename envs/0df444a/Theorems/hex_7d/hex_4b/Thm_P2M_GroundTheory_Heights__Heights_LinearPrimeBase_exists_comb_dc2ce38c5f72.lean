-- Prove2me | Theorems.hex_7d.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_LinearPrimeBase_exists_comb_dc2ce38c5f72
-- name    : P2M_GroundTheory_Heights__Heights_LinearPrimeBase_exists_comb_dc2ce38c5f72
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:41:16.292146+00:00
-- url     : https://prove2.me/theorems/7d4bf6cd-eed4-51dc-8625-d7fa6ea6dbde
-- title:
--   P2 M Ground Theory Heights  Heights Linear Prime Base exists comb dc2ce38c5f72: P2 M Ground Theory Heights  Heights Linear Prime Base exists comb dc2ce38c5f72
-- statement:
--   The P2 M Ground Theory Heights  Heights Linear Prime Base exists comb dc2ce38c5f72 construction uses the P2 M Ground Theory Heights  Heights Linear Prime Base exists comb dc2ce38c5f72 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HeightKernels/PLinPrimeBase.lean#L21-L24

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

theorem P2M_GroundTheory_Heights__Heights_LinearPrimeBase_exists_comb_dc2ce38c5f72 {α : T → k} (hα : Submodule.span ℤ (Set.range α) = ⊤) (y : k) :
    ∃ n : T → ℤ, ∑ t, n t • α t = y := by sorry

alias «GroundTheory».«Heights₂».«Heights».«LinearPrimeBase».«exists_comb» := P2M_GroundTheory_Heights__Heights_LinearPrimeBase_exists_comb_dc2ce38c5f72
