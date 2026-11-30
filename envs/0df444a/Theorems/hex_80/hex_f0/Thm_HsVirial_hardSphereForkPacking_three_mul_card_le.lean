-- Prove2me | Theorems.hex_80.hex_f0.Thm_HsVirial_hardSphereForkPacking_three_mul_card_le
-- name    : HsVirial.hardSphereForkPacking_three_mul_card_le
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:40.856512+00:00
-- url     : https://prove2.me/theorems/80f06ae2-c4ad-4f46-bc45-f30a3097dc6d
-- title:
--   Hs Virial: hard Sphere Fork Packing three mul card le
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing three mul card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L46-L70
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L46-L70

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPacking_three_mul_card_le {k : Nat}
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P) :
    3 * P.card ≤ k := by sorry
