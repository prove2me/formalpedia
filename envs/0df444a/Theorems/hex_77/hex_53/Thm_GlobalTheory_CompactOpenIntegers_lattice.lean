-- Prove2me | Theorems.hex_77.hex_53.Thm_GlobalTheory_CompactOpenIntegers_lattice
-- name    : GlobalTheory.CompactOpenIntegers.lattice
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-08T02:24:21.663152+00:00
-- url     : https://prove2.me/theorems/7753512d-f213-59d9-a7c7-89e3eb6b11e7
-- title:
--   Compact Open Integers: lattice
-- statement:
--   The Compact Open Integers construction uses the lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L434-L497
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/T2SpaceAdeleRingNumberField.lean#L434-L497

import Definitions.hex_11.hex_56.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_HzUnit
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_eb.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_T2SpaceAdeleRingNumberField
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_55.hex_cc.Thm_GlobalTheory_AdelicMatrixLattice_lattice
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsDedekindDomain NumberField Matrix Topology
open scoped TensorProduct Pointwise
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenIntegers
variable {F E R : Type} [Field F] [Field E] [NumberField E] [Algebra F E] [CommRing R] [Algebra F R]
variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace (R ⊗[F] E)] [IsModuleTopology R (R ⊗[F] E)]

theorem GlobalTheory.CompactOpenIntegers.lattice {n : ℕ} {N : Submodule (𝓞 E) (Fin n → E)} (hN : Submodule.IsLattice E N) (O : AddSubgroup R)
    (hO : IsCompact (O : Set R)) {e : R} (heO : e ∈ O) (he : ∀ a ∈ O, e * a = a) {U : Set R} (hU : U ∈ nhds 0)
    (hUe : ∀ a ∈ U, e * a ∈ O) (Λ : AddSubgroup (Fin n → R ⊗[F] E))
    (hΛ : Λ = AddSubgroup.closure {y | ∃ a ∈ O, ∃ x ∈ N, y = fun i => a ⊗ₜ[F] x i}) :
    IsCompact (Λ : Set (Fin n → R ⊗[F] E)) ∧ IsOpen {y : Fin n → R ⊗[F] E | (e ⊗ₜ[F] (1 : E) : R ⊗[F] E) • y ∈ Λ} ∧
      (∀ y ∈ Λ, (e ⊗ₜ[F] (1 : E) : R ⊗[F] E) • y = y) ∧
      ∀ j, (e ⊗ₜ[F] (1 : E) : R ⊗[F] E) • Pi.single j (1 : R ⊗[F] E) ∈
        Submodule.span (R ⊗[F] E) (Λ : Set (Fin n → R ⊗[F] E)) := by sorry
