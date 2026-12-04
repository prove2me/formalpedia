-- Prove2me | Theorems.hex_89.hex_c7.Thm_GlobalTheory_HWL_FixedBasis_lattice
-- name    : GlobalTheory.HWL.FixedBasis.lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T02:11:51.504034+00:00
-- url     : https://prove2.me/theorems/89c7e695-3cbe-5d98-92ca-aa4d98a0fe70
-- title:
--   Fixed Basis: lattice
-- statement:
--   The Fixed Basis construction uses the lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomicKernelFixedBasisWittTensorLattic.lean#L470-L504
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsCyclotomicKernelFixedBasisWittTensorLattic.lean#L470-L504

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_e8.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicActionOnRootTower
import Definitions.hex_e1.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicKernelFixedBasisWittTensorLattic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.FixedBasis
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} (AI : LocAinf l P)
variable {G L O : Type} [Group G] [TopologicalSpace G] [Field L] [Algebra ℚ_[l] L] [CommRing O]
  [Algebra O L] [TopologicalSpace L] [Algebra ℤ_[l] O] [FiniteDimensional ℚ_[l] L]
  [IsTopologicalRing L] [T2Space L] [ContinuousSMul ℚ_[l] L]

theorem GlobalTheory.HWL.FixedBasis.lattice [Nontrivial O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
    (hc : ∀ c : ℤ_[l], algebraMap O L (algebraMap ℤ_[l] O c) =
      algebraMap ℚ_[l] L (algebraMap ℤ_[l] ℚ_[l] c)) (T : LocLat G ℚ_[l] L O)
    {W : Type} [CommRing W] [Nontrivial W] [Algebra ℤ_[l] W]
    (hW : IsAdicComplete (Ideal.span {((l : ℕ) : O ⊗[ℤ_[l]] W)}) (O ⊗[ℤ_[l]] W))
    (H : Subgroup G) (a : ↥H →* (W ≃ₐ[ℤ_[l]] W))
    (𝒩 : Set (Subgroup ↥H)) (hnorm : ∀ N ∈ 𝒩, N.Normal)
    (hdir : ∀ N ∈ 𝒩, ∀ N' ∈ 𝒩, ∃ N'' ∈ 𝒩, N'' ≤ N ∧ N'' ≤ N')
    (hfin : ∀ N ∈ 𝒩, Finite (↥H ⧸ N))
    (hopen : ∀ U ∈ nhds (1 : G), ∃ N ∈ 𝒩, ∀ ν ∈ N, (ν : G) ∈ U)
    (hbase : ∀ N ∈ 𝒩, ∀ [Fintype (↥H ⧸ N)] {μ : Type} [Fintype μ] [DecidableEq μ]
      (B : ↥H ⧸ N → Matrix μ μ ℤ_[l]) (q₀ : ↥H ⧸ N), IsUnit (B q₀).det →
      ∃ y : W, (∀ ν ∈ N, a ν y = y) ∧
        IsUnit (∑ q, a q.out y • (B q).map (algebraMap ℤ_[l] W)).det) :
    ∃ e : Module.Basis (Fin (Module.finrank O ↥T.L.T)) (O ⊗[ℤ_[l]] W) (TW (O ⊗[ℤ_[l]] W) T),
      ∀ (g : ↥H) i, TWact (Algebra.TensorProduct.map (AlgHom.id O O) (a g).toAlgHom) T (g : G)
        (e i) = e i := by sorry
