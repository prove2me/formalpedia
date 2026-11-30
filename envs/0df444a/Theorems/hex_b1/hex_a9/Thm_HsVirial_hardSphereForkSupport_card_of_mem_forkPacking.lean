-- Prove2me | Theorems.hex_b1.hex_a9.Thm_HsVirial_hardSphereForkSupport_card_of_mem_forkPacking
-- name    : HsVirial.hardSphereForkSupport_card_of_mem_forkPacking
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:34:08.075898+00:00
-- url     : https://prove2.me/theorems/b1a9d938-4322-560c-ab68-b387df5b6d4d
-- title:
--   Hs Virial: hard Sphere Fork Support card of mem fork Packing
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Support card of mem fork Packing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L34-L44
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereCompound.lean#L34-L44

import Definitions.hex_74.hex_a0.Def_HardSphereTreeEdges
import Definitions.hex_f0.hex_0d.Def_HardSphereCompound
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkSupport_card_of_mem_forkPacking {k : Nat}
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hP : hardSphereForkPacking T P)
    {f : HardSphereForkTriple k} (hf : f ∈ P) :
    (hardSphereForkSupport f).card = 3 := by sorry
