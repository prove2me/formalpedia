-- Prove2me | Theorems.hex_79.hex_2c.Thm_HsVirial_hardSphere_nbc_region_real_volume_le_of_separatedBlockMap
-- name    : HsVirial.hardSphere_nbc_region_real_volume_le_of_separatedBlockMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:15.225882+00:00
-- url     : https://prove2.me/theorems/792c4279-404b-55d1-88cf-b859dbe54ecb
-- title:
--   Hs Virial: hard Sphere nbc region real volume le of separated Block Map
-- statement:
--   The Hs Virial construction uses the hard Sphere nbc region real volume le of separated Block Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L207-L296
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L207-L296

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphere_nbc_region_real_volume_le_of_separatedBlockMap
    {k m q : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    (φ : HardSphereConfiguration k 3 →
      ((Fin m → (HSPosition 3 × HSPosition 3)) ×
        (Fin q → HSPosition 3)))
    (hφ : MeasurePreserving φ
      (volume : Measure (HardSphereConfiguration k 3))
      (volume : Measure ((Fin m → (HSPosition 3 × HSPosition 3)) ×
        (Fin q → HSPosition 3))))
    (hsubset : nbcRegion (V := Fin k)
        (hardSphereActiveExact (k := k) (d := 3)) T ⊆
      φ ⁻¹' hardSphereSeparatedBlockProductRegion m q) :
    (volume : Measure (HardSphereConfiguration k 3)).real
        (nbcRegion (V := Fin k)
          (hardSphereActiveExact (k := k) (d := 3)) T) ≤
      ((volume : Measure (HSPosition 3 × HSPosition 3)).real
          hardSphereSeparatedPairRegion) ^ m * hardSphereKappa ^ q := by sorry
