-- Prove2me | Theorems.hex_b1.hex_e0.Thm_GlobalTheory_T_jacquet_kernel_span_twisted_character
-- name    : GlobalTheory.T.jacquet_kernel_span_twisted_character
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:49:22.786439+00:00
-- url     : https://prove2.me/theorems/b1e0161b-30af-5a8a-aaf8-ef8ba35c0659
-- title:
--   T: jacquet kernel span twisted character
-- statement:
--   The T construction uses the jacquet kernel span twisted character property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetKernelSpanTwistedCharacterStatement.lean#L8-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/JacquetKernelSpanTwistedCharacterStatement.lean#L8-L18

import Mathlib
import Definitions.hex_e2.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetKernelSpanTwistedCharacter
import Mathlib
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_19.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetKernelSpanTwistedCharacterStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.LeibPhi Topology
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquet_kernel_span_twisted_character : ∀ {G G' W W' : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group G']
    [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
    (H U : Subgroup G) (hUH : U ≤ H) (_ : U.Normal) (θ : U →* ℂˣ) (ι : G' →* G)
    (_ : ∀ (m : G') (n : U), ∃ h : ι m * (n : G) * (ι m)⁻¹ ∈ U, θ ⟨_, h⟩ = θ n)
    (σ : Representation ℂ H W) (q : W →ₗ[ℂ] W'), IsSmooth σ →
    (∀ w, q w = 0 ↔ w ∈ Submodule.span ℂ {y | ∃ (u : U) (v : W), y = σ ⟨u, hUH u.2⟩ v - (θ u : ℂ) • v}) →
    (∀ g : G, (∃ h ∈ H, ∃ x : G', g = h * ι x) ∨
      ∃ u : U, ∃ hx : g * (u : G) * g⁻¹ ∈ H, (∀ w, σ ⟨_, hx⟩ w = w) ∧ θ u ≠ 1) →
    (∀ O ∈ 𝓝 (1 : G), ∃ K : Subgroup G, IsOpen (K : Set G) ∧ IsCompact (K : Set G) ∧ (K : Set G) ⊆ O) →
    ∀ f : cIndSpace H σ, (∀ x, q (f.1.1.1 (ι x)) = 0) → f ∈ twKer (cInd H σ) U θ := by sorry
