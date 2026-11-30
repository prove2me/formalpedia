-- Prove2me | Theorems.hex_a6.hex_3f.Thm_HsVirial_hardSphere_nbc_region_mem_separatedPair
-- name    : HsVirial.hardSphere_nbc_region_mem_separatedPair
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:42:18.713571+00:00
-- url     : https://prove2.me/theorems/a63f5eed-c5df-5932-8f23-07eecd3fb424
-- title:
--   Hs Virial: hard Sphere nbc region mem separated Pair
-- statement:
--   The Hs Virial construction uses the hard Sphere nbc region mem separated Pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L680-L709
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereTreeDifference.lean#L680-L709

import Definitions.hex_ad.hex_08.Def_HardSphereTree
import Definitions.hex_e2.hex_f4.Def_HardSphereGeometry
import Mathlib.LinearAlgebra.Matrix.Block
import Definitions.hex_83.hex_b4.Def_HardSphereTreeDifference
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphere_nbc_region_mem_separatedPair
    {k : Nat} [NeZero k] {r : HardSphereConfiguration k 3}
    {T : Finset (Sym2 (Fin k))} {a b c : Fin k}
    (hr : r ∈ nbcRegion (V := Fin k)
      (hardSphereActiveExact (k := k) (d := 3)) T)
    (hf : hardSphereFork T a b c) :
    hardSphereForkRelativePair r a b c ∈ hardSphereSeparatedPairRegion := by sorry
