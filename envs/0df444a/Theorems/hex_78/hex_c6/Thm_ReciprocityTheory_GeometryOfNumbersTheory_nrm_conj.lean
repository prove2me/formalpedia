-- Prove2me | Theorems.hex_78.hex_c6.Thm_ReciprocityTheory_GeometryOfNumbersTheory_nrm_conj
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.nrm_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T06:08:28.931367+00:00
-- url     : https://prove2.me/theorems/78c66a1c-2ed4-56b7-82e7-c3aa1cab857f
-- title:
--   Geometry Of Numbers Theory: nrm conj
-- statement:
--   The Geometry Of Numbers Theory construction uses the nrm conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountSt.lean#L22-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountSt.lean#L22-L25

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_b9.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountZSt
import Definitions.hex_5b.hex_12.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_EllipsoidSt
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
import Definitions.hex_9a.hex_40.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountSt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module
open scoped ComplexOrder
open MeasureTheory
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem ReciprocityTheory.GeometryOfNumbersTheory.nrm_conj (h : HermFam K V) (hinv : h.IsConjInv) (σ : K →+* ℂ) (x : V) :
    h.nrm (ComplexEmbedding.conjugate σ) x = h.nrm σ x := by sorry
