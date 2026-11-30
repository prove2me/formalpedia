-- Prove2me | Theorems.hex_ae.hex_90.Thm_HsVirial_hardSphereForkPackingFlatReversed_complement
-- name    : HsVirial.hardSphereForkPackingFlatReversed_complement
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T18:50:32.460816+00:00
-- url     : https://prove2.me/theorems/ae90447a-60d3-5374-b699-bd71b52242e2
-- title:
--   Hs Virial: hard Sphere Fork Packing Flat Reversed complement
-- statement:
--   The Hs Virial construction uses the hard Sphere Fork Packing Flat Reversed complement property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L528-L538
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/HardSphereForkPackingCoordinates.lean#L528-L538

import Definitions.hex_07.hex_ba.Def_HardSphereClosePair
import Definitions.hex_c6.hex_df.Def_HardSphereForkPackingCoordinates
set_option autoImplicit true
open HsVirial
open Set
open Metric
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section

theorem HsVirial.hardSphereForkPackingFlatReversed_complement {k : Nat} [NeZero k]
    {T : Finset (Sym2 (Fin k))}
    {P : Finset (HardSphereForkTriple k)}
    (hT : T ∈ treeUniverse (V := Fin k))
    (hP : hardSphereForkPacking T P)
    (i : Fin (hardSphereForkPackingComplementCard hT hP)) :
    hardSphereForkPackingFlatReversed hT hP
        (Fin.natAdd (P.card * 2) i) = false := by sorry
