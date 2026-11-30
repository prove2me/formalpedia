-- Prove2me | Theorems.hex_7c.hex_15.Thm_BookProof_QgFourierElim_eq_elimConfig_of_gauge_fixed
-- name    : BookProof.QgFourierElim.eq_elimConfig_of_gauge_fixed
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-11-01T18:29:53.621605+00:00
-- url     : https://prove2.me/theorems/7c15c4ac-691c-4c93-8bfe-1cf60e165182
-- title:
--   `BookProof.QgFourierElim.eq_elimConfig_of_gauge_fixed` (k : Mom) (w : Comp → ℂ) (h : ∀ mu nu i, formValue k (dGaugeF mu nu i) w = 0) : w = elimConfig k (fun p => w (eIdx p.1 p.2))
-- statement:
--   Prove the following Lean 4 theorem from `ChapterQgFourierElimination`.
--
--   `BookProof.QgFourierElim.eq_elimConfig_of_gauge_fixed` (k : Mom) (w : Comp → ℂ) (h : ∀ mu nu i, formValue k (dGaugeF mu nu i) w = 0) : w = elimConfig k (fun p => w (eIdx p.1 p.2))
--
--   Formalization note: Lean 4 identifier `BookProof.QgFourierElim.eq_elimConfig_of_gauge_fixed`.

-- Generated from ChapterQgFourierElimination.lean — theorem BookProof.QgFourierElim.eq_elimConfig_of_gauge_fixed
import Definitions.hex_ce.hex_fe.Def_ChapterScalaronFiberFL
import Definitions.hex_af.hex_31.Def_ChapterScalaronOuterFockFL
import Definitions.hex_c2.hex_4e.Def_ChapterQgVielbeinModeInstance
import Definitions.hex_75.hex_4b.Def_ChapterQgContinuumModeInstance
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_de.hex_d9.Def_ChapterQgOuterFockCoreFL
import Definitions.hex_4f.hex_6d.Def_ChapterA4
import Mathlib
import Definitions.hex_fb.hex_be.Def_ChapterQgFourierElimination
import Definitions.hex_1f.hex_83.Def_ChapterQgOuterFockFlow
import Definitions.hex_34.hex_a8.Def_ChapterQgFourierElimForms



open BookProof.ScalaronFiberFL BookProof.ScalaronOuterFockFL
open BookProof.QgVielbeinModeInstance BookProof.QgContinuumModeInstance
open BookProof.FarisLavine BookProof.QgOuterFockCoreFL

noncomputable section

theorem BookProof.QgFourierElim.eq_elimConfig_of_gauge_fixed (k : Mom) (w : Comp → ℂ)
    (h : ∀ mu nu i, formValue k (dGaugeF mu nu i) w = 0) :
    w = elimConfig k (fun p => w (eIdx p.1 p.2)) := by sorry
