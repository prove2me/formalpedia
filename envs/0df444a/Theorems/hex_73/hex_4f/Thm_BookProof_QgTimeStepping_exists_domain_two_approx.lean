-- Prove2me | Theorems.hex_73.hex_4f.Thm_BookProof_QgTimeStepping_exists_domain_two_approx
-- name    : BookProof.QgTimeStepping.exists_domain_two_approx
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-27T05:34:30.752843+00:00
-- url     : https://prove2.me/theorems/734fcc2f-8721-4455-9168-5663355bba47
-- title:
--   `BookProof.QgTimeStepping.exists_domain_two_approx` (v : H) {eps : ℝ} (heps : 0 < eps) : ∃ x : T.domain, T.op x ∈ T.domain ∧ ‖v - (x : H)‖ < eps
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgTimeStepping`.
--
--   `BookProof.QgTimeStepping.exists_domain_two_approx` (v : H) {eps : ℝ} (heps : 0 < eps) : ∃ x : T.domain, T.op x ∈ T.domain ∧ ‖v - (x : H)‖ < eps
--
--   Formalization note: Lean 4 identifier `BookProof.QgTimeStepping.exists_domain_two_approx`.

-- Generated from ChapterQgTimeStepping.lean — theorem BookProof.QgTimeStepping.exists_domain_two_approx
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_e2.hex_f9.Def_ChapterQgTruncationResolvent
import Mathlib
import Definitions.hex_a2.hex_b7.Def_ChapterQgTimeStepping
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
import Definitions.hex_78.hex_d5.Def_ChapterQgTimeIndependentFlow
open BookProof.QgTimeStepping



open Filter Topology
open BookProof.ChapterStoneResolvent BookProof.ChapterSirkTrotterKato
open BookProof.FarisLavine BookProof.EsaClosure BookProof.StoneBridge
open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgOuterFockCoreFL BookProof.QgTruncationResolvent

noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : UnboundedSelfAdjoint H)

theorem BookProof.QgTimeStepping.exists_domain_two_approx (v : H) {eps : ℝ} (heps : 0 < eps) :
    ∃ x : T.domain, T.op x ∈ T.domain ∧ ‖v - (x : H)‖ < eps := by sorry
