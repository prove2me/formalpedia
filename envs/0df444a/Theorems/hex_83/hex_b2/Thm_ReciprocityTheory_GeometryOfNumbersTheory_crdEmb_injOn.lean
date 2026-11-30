-- Prove2me | Theorems.hex_83.hex_b2.Thm_ReciprocityTheory_GeometryOfNumbersTheory_crdEmb_injOn
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.crdEmb_injOn
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:13:33.641198+00:00
-- url     : https://prove2.me/theorems/83b2f747-5aee-5d59-a7f2-c5cb2a29aa12
-- title:
--   Geometry Of Numbers Theory: crd Emb inj On
-- statement:
--   The Geometry Of Numbers Theory construction uses the crd Emb inj On property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStB.lean#L137-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStB.lean#L137-L145

import Definitions.hex_eb.hex_a5.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ArakelovDegreeEqDegreeOfFamily
import Definitions.hex_41.hex_cd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStA
import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.GeometryOfNumbersTheory
open NumberField Module MeasureTheory Set
open scoped Classical ComplexOrder
variable {K : Type*} [Field K] [NumberField K] {V : Type*} [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]

theorem ReciprocityTheory.GeometryOfNumbersTheory.crdEmb_injOn {r : ℕ} {v : Fin r → V} (hli : LinearIndependent K v) {x y : V}
    (hx : x ∈ Submodule.span K (Set.range v)) (hy : y ∈ Submodule.span K (Set.range v))
    (h : crdEmb hli x = crdEmb hli y) : x = y := by sorry
