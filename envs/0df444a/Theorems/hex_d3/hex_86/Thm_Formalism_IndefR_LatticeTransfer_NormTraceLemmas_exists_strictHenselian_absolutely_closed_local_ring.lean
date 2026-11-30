-- Prove2me | Theorems.hex_d3.hex_86.Thm_Formalism_IndefR_LatticeTransfer_NormTraceLemmas_exists_strictHenselian_absolutely_closed_local_ring
-- name    : Formalism.IndefR.LatticeTransfer.NormTraceLemmas.exists_strictHenselian_absolutely_closed_local_ring
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T07:13:18.171623+00:00
-- url     : https://prove2.me/theorems/d386cc9e-62bd-4cd7-b5d3-3cec3afed5e5
-- title:
--   Norm Trace Lemmas: exists strict Henselian absolutely closed local ring
-- statement:
--   The Norm Trace Lemmas construction uses the exists strict Henselian absolutely closed local ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsStrictHenselianAbsolutelyClosedLocalRing.lean#L20-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/ExistsStrictHenselianAbsolutelyClosedLocalRing.lean#L20-L29

import Mathlib
import Definitions.hex_90.hex_1f.Def_Formalism_LocalToGlobal_IndefiniteReal_AllPartsTransfer
import Definitions.hex_8d.hex_17.Def_Lemmata_RankOneOrbitForms_RankOneForm
import Definitions.hex_ad.hex_96.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsStrictHenselianAbsolutelyClosedLocalRing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.LatticeTransfer
open Formalism.IndefR.TransferLatticeStatement
open Formalism.IndefR.LatticeTransfer.NormTraceLemmas
variable {K : Type} [Field K] {G : Type} [Group G]
  {T : Type} [AddCommGroup T] [Module K T] [FiniteDimensional K T]

theorem Formalism.IndefR.LatticeTransfer.NormTraceLemmas.exists_strictHenselian_absolutely_closed_local_ring (τ : Representation K G T)
    (hirr : ∀ W : Submodule K T, (∀ g : G, ∀ w ∈ W, τ g w ∈ W) → W = ⊥ ∨ W = ⊤)
    (ε₀ ε : T →ₗ[K] T) (h1 : finrank K (LinearMap.range ε₀) = 1) :
    ∃ (γ δ : Fin (finrank K (LinearMap.range ε)) → G)
      (c : Matrix (Fin (finrank K (LinearMap.range ε))) (Fin (finrank K (LinearMap.range ε))) K),
      c.det ≠ 0 ∧
      (∀ i j, c i j = LinearMap.trace K T (ε₀ ∘ₗ τ (δ i) ∘ₗ ε ∘ₗ τ (γ j))) ∧
      (∀ i j, ε₀ ∘ₗ τ (δ i) ∘ₗ ε ∘ₗ τ (γ j) ∘ₗ ε₀ = c i j • ε₀) ∧
      ∑ j, ∑ i, c⁻¹ j i • (ε ∘ₗ τ (γ j) ∘ₗ ε₀ ∘ₗ τ (δ i) ∘ₗ ε) = ε := by sorry
