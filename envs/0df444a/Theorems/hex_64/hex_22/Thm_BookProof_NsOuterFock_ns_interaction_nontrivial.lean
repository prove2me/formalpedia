-- Prove2me | Theorems.hex_64.hex_22.Thm_BookProof_NsOuterFock_ns_interaction_nontrivial
-- name    : BookProof.NsOuterFock.ns_interaction_nontrivial
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:28:16.20798+00:00
-- url     : https://prove2.me/theorems/6422734c-7a7a-4093-a168-a4af200d2910
-- title:
--   `BookProof.NsOuterFock.ns_interaction_nontrivial` {n : ℕ} (hn : 2 ≤ n) (hlam : lam ≠ 0) : ∃ (r : Fin n × NsLoc) (I : Fin (n * 18)), parcelOf I ≠ r.1 ∧ nsVec bv nu lam mu gg n r I ≠
-- statement:
--   Prove the following Lean 4 theorem from `ChapterNsOuterFockFarisLavine`.
--
--   `BookProof.NsOuterFock.ns_interaction_nontrivial` {n : ℕ} (hn : 2 ≤ n) (hlam : lam ≠ 0) : ∃ (r : Fin n × NsLoc) (I : Fin (n * 18)), parcelOf I ≠ r.1 ∧ nsVec bv nu lam mu gg n r I ≠ 0
--
--   Formalization note: Lean 4 identifier `BookProof.NsOuterFock.ns_interaction_nontrivial`.

-- Generated from ChapterNsOuterFockFarisLavine.lean — theorem BookProof.NsOuterFock.ns_interaction_nontrivial
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_68.hex_a6.Def_ChapterDirectSumEsa
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_db.hex_82.Def_ChapterQgHermiteOscillatorEsa
import Definitions.hex_ce.hex_eb.Def_ChapterQgOuterFockEsa
import Definitions.hex_83.hex_e3.Def_ChapterQgOuterFockFarisLavine
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_2c.hex_3a.Def_ChapterSqSumOuterFamily
import Mathlib
import Definitions.hex_98.hex_73.Def_ChapterNsOuterFockFarisLavine
import Definitions.hex_e7.hex_ed.Def_ChapterBddBelowFiberSumEsa
import Definitions.hex_7b.hex_64.Def_ChapterGaussCoreQuadBounds
import Definitions.hex_16.hex_45.Def_ChapterLeafGaps
import Definitions.hex_06.hex_6a.Def_ChapterQgOuterFockInteractionFL
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa



open Finset MvPolynomial
open BookProof.FarisLavine BookProof.DirectSumEsa
open BookProof.HermiteProductCore BookProof.QgHermiteOscillator
open BookProof.QgOuterFock BookProof.QgOuterFockFL
open BookProof.QgOuterFockInteractionFL

noncomputable section

variable (bv : Fin 3 → ℝ) (nu lam mu gg : ℝ)

theorem BookProof.NsOuterFock.ns_interaction_nontrivial {n : ℕ} (hn : 2 ≤ n) (hlam : lam ≠ 0) :
    ∃ (r : Fin n × NsLoc) (I : Fin (n * 18)),
      parcelOf I ≠ r.1 ∧ nsVec bv nu lam mu gg n r I ≠ 0 := by sorry
