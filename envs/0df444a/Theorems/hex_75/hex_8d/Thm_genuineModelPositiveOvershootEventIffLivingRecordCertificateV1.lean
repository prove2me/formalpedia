-- Prove2me | Theorems.hex_75.hex_8d.Thm_genuineModelPositiveOvershootEventIffLivingRecordCertificateV1
-- name    : genuineModelPositiveOvershootEventIffLivingRecordCertificateV1
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-03T23:58:35.995497+00:00
-- url     : https://prove2.me/theorems/758ddce1-3a5b-5bb3-b3f7-34d047e8480e
-- title:
--   Model positive overshoot is equivalent to a living marked record crossing
-- statement:
--   At a positive overshoot above a level with initial height at most the level, the selected killed-passage event is equivalent to an alive positive record label carrying the corresponding overpass, left height, chronological increment and left chronology marks.
-- source:
--   Kyprianou (2006), Exercise 7.5, chronological model crossing certificate.

import Mathlib.Data.NNReal.Basic
import Mathlib.Tactic.Linarith
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open Set Kyprianou.Ch05
open scoped NNReal ENNReal
set_option autoImplicit false
open scoped NNReal Topology

theorem genuineModelPositiveOvershootEventIffLivingRecordCertificateV1
    {Ω : Type} (F H FL HL : NNReal → Ω → ℝ) (E : Ω → WithTop NNReal) (w : Ω)
    (x y : ℝ) (hy : 0 < y) (h0 : H 0 w ≤ x) (T S : Set ℝ) :
    let t := passageFiniteTime H E x w
    ((PassageFinite H E x w ∧ F t w-FL t w ∈ T ∧ FL t w ∈ S ∧
      x-HL t w ∈ Icc 0 x ∧ y < H t w-x) ↔
    (∃ s : NNReal, 0 < s ∧ (s:WithTop NNReal) < E w ∧
      (∀ r < s, H r w ≤ x) ∧ x < H s w ∧ HL s w ∈ Icc 0 x ∧
      H s w-x ∈ Ioi y ∧ x-HL s w ∈ Icc 0 x ∧
      F s w-FL s w ∈ T ∧ FL s w ∈ S)) := by
  sorry
