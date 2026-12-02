-- Prove2me | Theorems.hex_ce.hex_9b.Thm_HodgeComputer_Formal_CechDeRham_complex_doubleCech_incl_qi
-- name    : HodgeComputer.Formal.CechDeRham.complex_doubleCech_incl_qi
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:05:06.603703+00:00
-- url     : https://prove2.me/theorems/ce9bc214-cd4a-5b9e-8bad-b832a7fa086e
-- title:
--   HodgeComputer lemma: complex doubleCech incl qi
-- statement:
--   Formal theorem `HodgeComputer.Formal.CechDeRham.complex_doubleCech_incl_qi` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Complex.lean

import Definitions.hex_0f.hex_57.Def_HodgeComputerFormal_CechDeRham_Complex2

open CategoryTheory AlgebraicGeometry

universe u

theorem HodgeComputer.Formal.CechDeRham.complex_doubleCech_incl_qi {K : Type u} [CommRing K] {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) [X.IsSeparated]
    (U V : HodgeComputer.CechDeRham.FinAffineCover X) :
    (HodgeComputer.CechDeRham.doubleCechIncl sX U V).IsQuasiIso := by
  sorry
