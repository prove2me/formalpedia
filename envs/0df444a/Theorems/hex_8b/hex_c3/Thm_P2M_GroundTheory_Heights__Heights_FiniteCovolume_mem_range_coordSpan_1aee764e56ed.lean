-- Prove2me | Theorems.hex_8b.hex_c3.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_range_coordSpan_1aee764e56ed
-- name    : P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_range_coordSpan_1aee764e56ed
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:38:54.103523+00:00
-- url     : https://prove2.me/theorems/8bc30bbb-f8a2-5adb-b075-5923049f4798
-- title:
--   P2 M Ground Theory Heights  Heights Finite Covolume mem range coord Span 1aee764e56ed: P2 M Ground Theory Heights  Heights Finite Covolume mem range coord Span 1aee764e56ed
-- statement:
--   The P2 M Ground Theory Heights  Heights Finite Covolume mem range coord Span 1aee764e56ed construction uses the P2 M Ground Theory Heights  Heights Finite Covolume mem range coord Span 1aee764e56ed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L28-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/FiniteCovolume/PAdelicLatticeDictionary.lean#L28-L43

import Mathlib
import Definitions.hex_16.hex_15.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_RelIndexNeZeroAndLeOfNsmulMem
import Definitions.hex_5c.hex_dc.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_PAdelicLatticeDictionary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume
open Module Matrix TensorProduct NumberField IsDedekindDomain GroundTheory.Automorphic
open scoped Pointwise
variable {F E : Type*} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  [Algebra.IsQuadraticExtension F E]
variable {W : Type*} [AddCommGroup W] [Module E W] {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {κ : Type*} [Fintype κ] (b : Basis κ F E) (v : Basis ι E W)

theorem P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_range_coordSpan_1aee764e56ed {c : F} (hc : c ≠ 0) {x : W}
    (hx : ∀ i k, IsIntegral ℤ (c * b.repr (v.repr x i) k)) :
    x ∈ LinearMap.range (coordSpan b v c) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«FiniteCovolume».«mem_range_coordSpan» := P2M_GroundTheory_Heights__Heights_FiniteCovolume_mem_range_coordSpan_1aee764e56ed
