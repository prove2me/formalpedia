-- Prove2me | Theorems.hex_87.hex_be.Thm_ReciprocityTheory_GeometryOfNumbersTheory_qC_crdEmb
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.qC_crdEmb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:36:56.493596+00:00
-- url     : https://prove2.me/theorems/87be7679-215f-51e3-852e-eb2df10ab4b5
-- title:
--   Geometry Of Numbers Theory: q C crd Emb
-- statement:
--   The Geometry Of Numbers Theory construction uses the q C crd Emb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L117-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L117-L121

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

theorem ReciprocityTheory.GeometryOfNumbersTheory.qC_crdEmb (h : HermFam K V) {r : ℕ} {v : Fin r → V}
    (hli : LinearIndependent K v) {x : V} (hx : x ∈ Submodule.span K (Set.range v))
    (w : {w : InfinitePlace K // w.IsComplex}) :
    qC (h.gram w.1.embedding v) (fun i => (crdEmb hli x i).2 w) = (h.form w.1.embedding x x).re := by sorry
