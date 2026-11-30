-- Prove2me | Theorems.hex_87.hex_55.Thm_ReciprocityTheory_GeometryOfNumbersTheory_le_volume_ellS
-- name    : ReciprocityTheory.GeometryOfNumbersTheory.le_volume_ellS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T08:36:55.902664+00:00
-- url     : https://prove2.me/theorems/8755459d-e59d-5e3e-ae6f-57dd0fe5c243
-- title:
--   Geometry Of Numbers Theory: le volume ell S
-- statement:
--   The Geometry Of Numbers Theory construction uses the le volume ell S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L265-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/GeometryOfNumbers/LatticeCovolumes/CountStC.lean#L265-L285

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

theorem ReciprocityTheory.GeometryOfNumbersTheory.le_volume_ellS (h : HermFam K V) {r : ℕ} (hr : 0 < r) {v : Fin r → V}
    (hli : LinearIndependent K v) {R : ℝ} (hR : 0 < R) :
    (∏ w, (2 * R / Real.sqrt r) ^ r / Real.sqrt (gramR h v w).det) *
        ∏ w : {w : InfinitePlace K // w.IsComplex},
          (2 * R ^ 2 / r) ^ r / (h.gram w.1.embedding v).det.re ≤
      (volume (ellS h v R)).toReal := by sorry
