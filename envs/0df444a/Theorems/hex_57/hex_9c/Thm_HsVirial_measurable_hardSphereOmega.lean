-- Prove2me | Theorems.hex_57.hex_9c.Thm_HsVirial_measurable_hardSphereOmega
-- name    : HsVirial.measurable_hardSphereOmega
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:29:54.221354+00:00
-- url     : https://prove2.me/theorems/579c9eda-9f4e-4c8d-84d3-b44c77f8b8d2
-- title:
--   Hs Virial: measurable hard Sphere Omega
-- statement:
--   The Hs Virial construction uses the measurable hard Sphere Omega property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L133-L146
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L133-L146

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

theorem HsVirial.measurable_hardSphereOmega {k d : Nat} [NeZero k] :
    Measurable
      (fun r : HardSphereConfiguration k d =>
        (mayerKernel (hardSphereActiveExact r) : ℝ)) := by sorry
