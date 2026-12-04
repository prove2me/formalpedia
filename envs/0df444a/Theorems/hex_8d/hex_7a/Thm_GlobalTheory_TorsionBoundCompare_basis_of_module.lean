-- Prove2me | Theorems.hex_8d.hex_7a.Thm_GlobalTheory_TorsionBoundCompare_basis_of_module
-- name    : GlobalTheory.TorsionBoundCompare.basis_of_module
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:56:07.075048+00:00
-- url     : https://prove2.me/theorems/8d7a6de9-d7fa-4aad-b6c1-a3d1f93d3016
-- title:
--   Torsion Bound Compare: basis of module
-- statement:
--   The Torsion Bound Compare construction uses the basis of module property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteGaloisMemFixingSubgroupMaxUnramified.lean#L160-L212
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/AbsoluteGaloisMemFixingSubgroupMaxUnramified.lean#L160-L212

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6d.hex_12.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SelmerWindowSums
import Definitions.hex_cb.hex_96.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FinrankCyclotomicExtAndCyclotomicCharSurjective
import Definitions.hex_8d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InclWFrobIter
import Definitions.hex_bb.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DeRhamJumpDescentStatement
import Definitions.hex_4b.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GaloisUniformizerRingStableStatement
import Definitions.hex_ad.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIntegersFiniteExtensionOpenStatement
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsoluteGaloisMemFixingSubgroupMaxUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionBoundCompare
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.SelmerFiniteUnramified
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL]
    [CommRing O] [Algebra O LL] [TopologicalSpace LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {W : LocWach PD LL O v n} {Z R RA : Type} [CommRing Z] [CommRing R] [CommRing RA] [Algebra Z O]
    [Algebra Z R] [Algebra O RA] {inclR : RA →ₐ[O] O ⊗[Z] R} {φR : O ⊗[Z] R →ₐ[O] O ⊗[Z] R}
    {gR : G → (O ⊗[Z] R →ₐ[O] O ⊗[Z] R)} {πA : RA}
    (E : EtTie W RA (O ⊗[Z] R) inclR φR gR πA) (A : Subring R)
    (hA : ∀ (lam : O →ₗ[Z] Z) a, cf lam (sc E a) ∈ A) {Y : LocLat G Qp LL O}
    {J ι : Type} [Fintype J] [Fintype ι] (o : Module.Basis J Z O)
include hA o

theorem GlobalTheory.TorsionBoundCompare.basis_of_module (ξ π : R) (hξ : IsUnit ξ) (hQ : ∀ k, sc E (W.Q ^ k) = (1 : O) ⊗ₜ[Z] (ξ ^ k))
    (hπ : sc E letπ = (1 : O) ⊗ₜ[Z] π) (σ : G → R → R)
    (hσ : ∀ g a, gR g ((1 : O) ⊗ₜ[Z] a) = (1 : O) ⊗ₜ[Z] σ g a)
    (hσA : ∀ g, ∀ a ∈ A, σ g a ∈ A ∧ ∃ b ∈ A, σ g a - a = π * b)
    (N : Submodule (LetA O n) (W.DD Y)) (b : Module.Basis ι (LetA O n) ↥N)
    (hli : LinearIndependent (O ⊗[Z] R) fun i => E.jD Y (b i : W.DD Y))
    (hsp : Submodule.span (O ⊗[Z] R) (Set.range fun i => E.jD Y (b i : W.DD Y)) = ⊤) (M₀ h₀ : ℕ)
    (h1 : ∀ x ∈ N, W.Q ^ M₀ • W.φD Y x ∈ N)
    (h2 : ∀ y ∈ N, W.Q ^ h₀ • y ∈ Submodule.span (LetA O n) (W.φD Y '' (N : Set (W.DD Y))))
    (h3 : ∀ g ∈ W.GKs, ∀ x ∈ N, W.γD Y (W.resΓ g) x - x ∈ (Ideal.span {(letπ : LetA O n)}) • N) :
    ∃ (r : ℕ) (m : Fin r → TW (O ⊗[Z] R) Y), Function.Bijective (cmb m) ∧
      (∀ g, W.resΓ g = 1 → ∀ i, TWact (gR g) Y g (m i) = m i) ∧
      (∃ Pm Pi : Matrix (Fin r) (Fin r) R, Pm * Pi = 1 ∧ Pi * Pm = 1 ∧
        (∀ i, TWmap φR Y (m i) = cmb m (Pm i)) ∧ (∀ i j, ξ ^ M₀ * Pm i j ∈ A) ∧
        (∀ i j, ξ ^ h₀ * Pi i j ∈ A)) ∧
      ∀ g ∈ W.GKs, ∀ a : Fin r → R, (∀ j, a j ∈ A) → ∃ a' : Fin r → R, (∀ j, a' j ∈ A) ∧
        TWact (gR g) Y g (cmb m a) - cmb m a = ((1 : O) ⊗ₜ[Z] π : O ⊗[Z] R) • cmb m a' := by sorry
