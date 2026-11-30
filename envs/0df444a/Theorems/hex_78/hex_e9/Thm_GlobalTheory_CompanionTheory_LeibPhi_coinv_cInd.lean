-- Prove2me | Theorems.hex_78.hex_e9.Thm_GlobalTheory_CompanionTheory_LeibPhi_coinv_cInd
-- name    : GlobalTheory.CompanionTheory.LeibPhi.coinv_cInd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:13:26.49836+00:00
-- url     : https://prove2.me/theorems/78e9388d-4c12-5b59-9552-580df7e361c8
-- title:
--   Leib Phi: coinv c Ind
-- statement:
--   The Leib Phi construction uses the coinv c Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiGpCommutationHolds.lean#L33-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PhiGpCommutationHolds.lean#L33-L112

import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_08.hex_81.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapIntertwinesRestrictionStatement
import Definitions.hex_19.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetKernelSpanTwistedCharacterStatement
import Definitions.hex_c3.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientMapInducedSurjectiveIntertwinerStatement
import Definitions.hex_b0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentLeParabolicStatement
import Definitions.hex_df.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjUnipotentCharacterCompatStatement
import Definitions.hex_5c.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnipotentLiftParabolicProjStatement
import Definitions.hex_5e.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemParabolicIffMemEmbeddedStatement
import Definitions.hex_b7.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicProjEmbeddingCompatStatement
import Definitions.hex_84.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicDoubleCosetDichotomyStatement
import Definitions.hex_d4.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsClosedParabolicMulEmbeddedMirabolicStatement
import Definitions.hex_8d.hex_73.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EmbeddedSmallNeighbourhoodFactorStatement
import Definitions.hex_a5.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousParabolicProjStatement
import Definitions.hex_72.hex_36.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousMirabolicEmbeddingStatement
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicUnipotentNormalStatement
import Definitions.hex_36.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionTwistEquivStatement
import Definitions.hex_ce.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactInductionCongrEquivStatement
import Definitions.hex_28.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeFunctorTwistEquivStatement
import Definitions.hex_d3.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusParabolicProjFactorStatement
import Definitions.hex_d9.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PhiGpCommutationHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LeibPhi
variable {G G' W W' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G'] [TopologicalSpace G']
    [IsTopologicalGroup G'] [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']

theorem GlobalTheory.CompanionTheory.LeibPhi.coinv_cInd (H U : Subgroup G) (hUH : U ≤ H) (hUn : U.Normal) (θ : U →* ℂˣ) (ι : G' →* G)
    (hι : Continuous ι) (hstab : ∀ (m : G') (n : U), ∃ h : ι m * (n : G) * (ι m)⁻¹ ∈ U, θ ⟨_, h⟩ = θ n)
    (H' : Subgroup G') (hH' : ∀ x, x ∈ H' ↔ ι x ∈ H)
    (σ : Representation ℂ H W) (hσ : IsSmooth σ) (σ' : Representation ℂ H' W') (q : W →ₗ[ℂ] W')
    (hqs : Function.Surjective q)
    (hq : ∀ (h : H') (hh : ι h ∈ H) (w : W), q (σ ⟨ι h, hh⟩ w) = σ' h (q w))
    (hker : ∀ w, q w = 0 ↔ w ∈ Submodule.span ℂ {y | ∃ (u : U) (v : W), y = σ ⟨u, hUH u.2⟩ v - (θ u : ℂ) • v})
    (hD : ∀ g : G, (∃ h ∈ H, ∃ x : G', g = h * ι x) ∨
      ∃ u : U, ∃ hx : g * (u : G) * g⁻¹ ∈ H, (∀ w, σ ⟨_, hx⟩ w = w) ∧ θ u ≠ 1)
    (hcl : IsClosed {g : G | ∃ h ∈ H, ∃ x : G', g = h * ι x})
    (hemb : ∀ K' ∈ 𝓝 (1 : G'), ∃ K ∈ 𝓝 (1 : G), ∀ x : G', ∀ h ∈ H, ∀ κ ∈ K, ι x = h * κ →
      ∃ h' ∈ H', ∃ κ' ∈ K', x = h' * κ')
    (hbase : ∀ O ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ O)
    (hcomp : ∃ K' ∈ 𝓝 (1 : G'), IsCompact K') :
    Nonempty ((twAct (cInd H σ) U θ ι hstab).Equiv (cInd H' σ')) := by sorry
