-- Prove2me | Theorems.hex_6c.hex_5a.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_support_excision_affine
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_affine
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:21:12.515159+00:00
-- url     : https://prove2.me/theorems/6c5a9963-6c53-5d5f-80af-141fbcf7e7a2
-- title:
--   HodgeComputer lemma: cechDeRham support excision affine
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_affine` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_92.hex_33.Def_HodgeComputerFormal_CechDeRham_SupportExcision

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

universe u

theorem HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_affine {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}
    (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤) (Q : ExcisionCoverQuad U V) :
    (Q.map sX).IsQuasiIso := by
  sorry
