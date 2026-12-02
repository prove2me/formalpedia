-- Prove2me | Theorems.hex_51.hex_71.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_support_excision_qi
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_qi
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:21:08.90343+00:00
-- url     : https://prove2.me/theorems/51719362-68c0-5ae0-b163-abba64bafd2d
-- title:
--   ## Public Excision, Supported Mayer–Vietoris, and Local-to-Global Vanishing -/
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_qi` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_92.hex_33.Def_HodgeComputerFormal_CechDeRham_SupportExcision

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

universe u

theorem HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_qi {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    (Q : ExcisionCoverQuad U V) : (Q.map sX).IsQuasiIso := by
  sorry
