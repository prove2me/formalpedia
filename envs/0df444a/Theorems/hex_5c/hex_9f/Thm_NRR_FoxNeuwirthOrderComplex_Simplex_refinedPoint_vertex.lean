-- Prove2me | Theorems.hex_5c.hex_9f.Thm_NRR_FoxNeuwirthOrderComplex_Simplex_refinedPoint_vertex
-- name    : NRR.FoxNeuwirthOrderComplex.Simplex.refinedPoint_vertex
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T11:30:57.826855+00:00
-- url     : https://prove2.me/theorems/5c9fb08b-fa56-5ed3-9cf6-cf796a29917c
-- title:
--   Simplex: refined Point vertex
-- statement:
--   The Simplex construction uses the refined Point vertex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionCharts.lean#L197-L204
-- source:
--   https://github.com/akopjan/NRR-AAK/blob/9e57be63320f29cbb8d2da7c4a8ad6afdef681eb/NRR/PrimePolyhedron/FoxNeuwirth/SubdivisionCharts.lean#L197-L204

import Definitions.hex_30.hex_37.Def_NRR_PrimePolyhedron_FoxNeuwirth_OrderComplexRealization
import Definitions.hex_ad.hex_20.Def_NRR_PrimePolyhedron_FiniteCells
import Definitions.hex_bc.hex_81.Def_NRR_OddSphereDegree_AlgebraicTopology_IteratedSubdivisionSmallSimplex
import Definitions.hex_17.hex_bb.Def_NRR_PrimePolyhedron_FoxNeuwirth_SubdivisionCharts
set_option autoImplicit true
open NRR
open scoped BigOperators
open SphereOddDegree
open SphereOddDegree.AffineBarycentricSubdivision
open NRR.FoxNeuwirthOrderComplex
variable {p d : Nat}
open NRR.FoxNeuwirthOrderComplex.Simplex
variable (s : Simplex p (p - 1))

theorem NRR.FoxNeuwirthOrderComplex.Simplex.refinedPoint_vertex
    (N : Nat) (rho : RefinementWord p N) (i : Fin p) :
    s.refinedPoint N rho
        (StandardSimplex.ofDelta (stdSimplex.vertex (S := Real)
          (Fin.cast (Nat.sub_add_cancel (Nat.pos_of_ne_zero
            (by intro h; subst p; exact Fin.elim0 i))).symm i))) =
      s.refinedVertex N rho i := by sorry

attribute [defeq] NRR.FoxNeuwirthOrderComplex.Simplex.refinedPoint_vertex
