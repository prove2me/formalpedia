-- Prove2me | Theorems.hex_ba.hex_50.Thm_GroundTheory_Automorphic_GJMatrix_addChar_sum
-- name    : GroundTheory.Automorphic.GJMatrix.addChar_sum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:01:08.364744+00:00
-- url     : https://prove2.me/theorems/ba5085ae-da3d-53d8-9103-26fc6398cc7a
-- title:
--   GJMatrix: add Char sum
-- statement:
--   The GJMatrix construction uses the add Char sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L213-L219
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/GL2/GJMatrixFinite.lean#L213-L219

import Mathlib
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_47.hex_be.Def_GroundTheory_AutomorphicForms_ReductionMeasure
import Definitions.hex_d1.hex_1e.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJMatrix
open GroundTheory.Global NumberField IsDedekindDomain MeasureTheory Measure Filter Topology
open scoped NumberField.AdeleRing nonZeroDivisors Pointwise
noncomputable section
variable (K : Type*) [Field K] [NumberField K] {ι : Type*} [Fintype ι]
variable {K}
omit [NumberField K]

theorem GroundTheory.Automorphic.GJMatrix.addChar_sum {G κ : Type*} [AddCommMonoid G] (χ : AddChar G Circle) (s : Finset κ)
    (a : κ → G) : (χ (∑ i ∈ s, a i) : ℂ) = ∏ i ∈ s, (χ (a i) : ℂ) := by sorry
