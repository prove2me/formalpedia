-- Prove2me | Theorems.hex_91.hex_57.Thm_HsVirial_norm_mayerKernel_real_le_card
-- name    : HsVirial.norm_mayerKernel_real_le_card
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:35.470358+00:00
-- url     : https://prove2.me/theorems/9157f719-7486-599d-8c52-a7241e59e1e3
-- title:
--   Hs Virial: norm mayer Kernel real le card
-- statement:
--   The Hs Virial construction uses the norm mayer Kernel real le card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L325-L353
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L325-L353

import Definitions.hex_e8.hex_d4.Def_MayerNBC
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Sym.Sym2.Order
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Definitions.hex_42.hex_d1.Def_HardSphereNBC
set_option autoImplicit true
open HsVirial
open Set
open Metric
open SimpleGraph
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.norm_mayerKernel_real_le_card {V : Type*} [Fintype V] [DecidableEq V]
    [LinearOrder (Sym2 V)] (x : Sym2 V → Bool) :
    ‖(mayerKernel x : ℝ)‖ ≤
      (completeConnectedEdgeSubsets (V := V)).card := by sorry
