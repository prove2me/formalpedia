-- Prove2me | Theorems.hex_b6.hex_51.Thm_Kyprianou_Ch06_Bridges_ProdPriorTailShiftImagesDisjointV2
-- name    : Kyprianou.Ch06.Bridges.ProdPriorTailShiftImagesDisjointV2
-- status  : Proved
-- author  : @WillR
-- created : 2026-12-01T13:38:10.893421+00:00
-- url     : https://prove2.me/theorems/b65107f6-16d8-59c4-b430-cb6ef028dcfd
-- title:
--   Prior and tail shifted images are disjoint
-- statement:
--   Shifted prior (zero) and tail (positive) images never overlap; disjointness supporting strict-cut prior/tail split.
-- source:
--   Kyprianou (2006) Theorem 6.15 proof plan post 0398e7da; strict-cut strategy 793778fa for e7998f18: zero vs positive images.

import Mathlib.Data.NNReal.Defs
open scoped NNReal
set_option autoImplicit false

theorem Kyprianou.Ch06.Bridges.ProdPriorTailShiftImagesDisjointV2
    (E : Type) (s : NNReal) :
    Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | a.1 ≤ s} ∩ Set.image (fun a : NNReal × E => (a.1 - s, a.2)) {a | s < a.1} = ∅ := by sorry
