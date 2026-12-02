-- Prove2me | Theorems.hex_69.hex_fe.Thm_HodgeComputer_FourPlusTwoResidual_Proof_cechDeRham_support_excision_le
-- name    : HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_le
-- status  : Proved
-- author  : @benediamond
-- created : 2026-12-02T16:21:14.116735+00:00
-- url     : https://prove2.me/theorems/69fe57ac-8104-5695-b549-b34198e4c145
-- title:
--   HodgeComputer lemma: cechDeRham support excision le
-- statement:
--   Formal theorem `HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_le` in the `four-plus-two-residual` algebraic Čech–de Rham and Gauss–Manin Hodge certificate proof.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_92.hex_33.Def_HodgeComputerFormal_CechDeRham_SupportExcision

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace HodgeComputer.CechDeRham

universe u

theorem HodgeComputer.FourPlusTwoResidual.Proof.cechDeRham_support_excision_le {K : Type u} [CommRing K] {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V V₁ : X.Opens} (hV₁V : V₁ ≤ V) (hUV₁ : U ⊔ V₁ = ⊤)
    (CovV₁ : FinAffineCover V₁.toScheme)
    (hQ₁ : ∀ Q₁ : ExcisionCoverQuad U V₁, (Q₁.map sX).IsQuasiIso)
    (hQ₂ : ∀ Q₂ : ExcisionCoverQuad (V.ι ⁻¹ᵁ U) (V.ι ⁻¹ᵁ V₁), (Q₂.map (V.ι ≫ sX)).IsQuasiIso)
    (Q : ExcisionCoverQuad U V) : (Q.map sX).IsQuasiIso := by
  sorry
