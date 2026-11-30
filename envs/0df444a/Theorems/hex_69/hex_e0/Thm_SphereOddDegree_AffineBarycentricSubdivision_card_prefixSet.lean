-- Prove2me | Theorems.hex_69.hex_e0.Thm_SphereOddDegree_AffineBarycentricSubdivision_card_prefixSet
-- name    : SphereOddDegree.AffineBarycentricSubdivision.card_prefixSet
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:14:45.911181+00:00
-- url     : https://prove2.me/theorems/69e07389-e332-4323-9312-ba33216f2af3
-- title:
--   Affine Barycentric Subdivision: card prefix Set
-- statement:
--   The Affine Barycentric Subdivision construction uses the card prefix Set property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L202-L210
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/AffineBarycentricSubdivisionCarrier.lean#L202-L210

import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_a9.hex_3d.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineSubdivisionDeterminant
import Definitions.hex_02.hex_f5.Def_NRR_PrimePolyhedron_FoxNeuwirth_AffineBarycentricSubdivisionCarrier
set_option autoImplicit true
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
open scoped BigOperators
open Finset
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision

theorem SphereOddDegree.AffineBarycentricSubdivision.card_prefixSet
    (n : Nat) (pi : Equiv.Perm (Fin (n + 1)))
    (r : Fin (n + 1)) :
    (prefixSet n pi r).card = r.1 + 1 := by sorry
