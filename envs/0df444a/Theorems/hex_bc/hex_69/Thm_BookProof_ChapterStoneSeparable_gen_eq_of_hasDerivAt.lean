-- Prove2me | Theorems.hex_bc.hex_69.Thm_BookProof_ChapterStoneSeparable_gen_eq_of_hasDerivAt
-- name    : BookProof.ChapterStoneSeparable.gen_eq_of_hasDerivAt
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-20T05:01:34.217014+00:00
-- url     : https://prove2.me/theorems/bc698937-a5ca-40df-a1ef-f30ab1478acf
-- title:
--   `BookProof.ChapterStoneSeparable.gen_eq_of_hasDerivAt` (T : UnboundedSelfAdjoint H) (G : WeakMeasurableUnitaryGroup H) (h : ∀ x : T.domain, HasDerivAt (fun t : ℝ => G.U t (x : H))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterStoneSeparable`.
--
--   `BookProof.ChapterStoneSeparable.gen_eq_of_hasDerivAt` (T : UnboundedSelfAdjoint H) (G : WeakMeasurableUnitaryGroup H) (h : ∀ x : T.domain, HasDerivAt (fun t : ℝ => G.U t (x : H)) ((-Complex.I) • T.op x) 0) : G.gen = T
--
--   Formalization note: Lean 4 identifier `BookProof.ChapterStoneSeparable.gen_eq_of_hasDerivAt`.

-- Generated from ChapterStoneSeparable.lean — theorem BookProof.ChapterStoneSeparable.gen_eq_of_hasDerivAt
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Mathlib
import Definitions.hex_9f.hex_0e.Def_ChapterStoneSeparable
import Definitions.hex_15.hex_b3.Def_ChapterStoneConverse
import Definitions.hex_18.hex_38.Def_ChapterStoneMeasurable
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.ChapterStoneMeasurable
open BookProof.ChapterStoneMeasurable
open BookProof.ChapterStoneSeparable


open scoped InnerProductSpace
open Filter Topology


open BookProof.ChapterStoneResolvent BookProof.ChapterStoneMeasurable

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [TopologicalSpace.SeparableSpace H]

theorem BookProof.ChapterStoneSeparable.gen_eq_of_hasDerivAt (T : UnboundedSelfAdjoint H) (G : WeakMeasurableUnitaryGroup H)
    (h : ∀ x : T.domain, HasDerivAt (fun t : ℝ => G.U t (x : H)) ((-Complex.I) • T.op x) 0) :
    G.gen = T := by sorry
