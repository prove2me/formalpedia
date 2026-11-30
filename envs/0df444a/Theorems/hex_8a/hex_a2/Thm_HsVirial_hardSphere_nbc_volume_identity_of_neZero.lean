-- Prove2me | Theorems.hex_8a.hex_a2.Thm_HsVirial_hardSphere_nbc_volume_identity_of_neZero
-- name    : HsVirial.hardSphere_nbc_volume_identity_of_neZero
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:30:47.359648+00:00
-- url     : https://prove2.me/theorems/8aa24ee9-f449-5178-a185-c5d652611d85
-- title:
--   Hs Virial: hard Sphere nbc volume identity of ne Zero
-- statement:
--   The Hs Virial construction uses the hard Sphere nbc volume identity of ne Zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L485-L507
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereNBC.lean#L485-L507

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

theorem HsVirial.hardSphere_nbc_volume_identity_of_neZero
    {k d : Nat} [NeZero k] (_hk : 2 ≤ k) :
    (k.factorial : ℝ) *
        |hardSphereBk (k := k) (d := d)| =
      ∑ T ∈ treeUniverse (V := Fin k),
        hardSphereNBCVolume (k := k) (d := d) T := by sorry
