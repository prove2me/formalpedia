-- Prove2me | Theorems.hex_67.hex_3c.Thm_HsVirial_hardSphereEdgeDistance_lt_one_of_overlap
-- name    : HsVirial.hardSphereEdgeDistance_lt_one_of_overlap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:09.907272+00:00
-- url     : https://prove2.me/theorems/673c0e6c-fc31-5af5-949c-e92cc3402c83
-- title:
--   Hs Virial: hard Sphere Edge Distance lt one of overlap
-- statement:
--   The Hs Virial construction uses the hard Sphere Edge Distance lt one of overlap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L202-L213
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L202-L213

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

theorem HsVirial.hardSphereEdgeDistance_lt_one_of_overlap {k d : Nat} [NeZero k]
    (r : HardSphereConfiguration k d) {e : Sym2 (Fin k)}
    (he : e ∈ (overlapGraph (hardSphereActiveExact r)).edgeSet) :
    hardSphereEdgeDistance (hardSpherePosition r) e < (1 : ℝ) := by sorry
