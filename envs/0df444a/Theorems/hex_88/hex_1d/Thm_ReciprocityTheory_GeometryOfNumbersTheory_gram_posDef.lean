-- Prove2me | Theorems.hex_88.hex_1d.Thm_ReciprocityTheory_GeometryOfNumbersTheory_gram_posDef
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.gram_posDef
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T11:06:03.39122+00:00
-- url     : https://prove2.me/theorems/881d7a30-d000-53a0-a969-992a227d4711
-- title:
--   Geometry Of Numbers Theory: gram pos Def
-- statement:
--   The Geometry Of Numbers Theory construction uses the gram pos Def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L19-L20

import Definitions.hex_42.hex_10.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStB
import Definitions.hex_bc.hex_f3.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_CountStC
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

theorem ReciprocityTheory.GeometryOfNumbersTheory.gram_posDef (h : HermFam K V) (σ : K →+* ℂ) {r : ℕ} {v : Fin r → V}
    (hli : LinearIndependent K v) : (h.gram σ v).PosDef := by sorry
