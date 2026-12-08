-- Prove2me | Theorems.hex_b0.hex_a0.Thm_GlobalTheory_PlaneEvX_exists_extend_ne_zero
-- name    : GlobalTheory.PlaneEvX.exists_extend_ne_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:50:58.505464+00:00
-- url     : https://prove2.me/theorems/b0a0c5b0-06ad-52ab-8a11-8de4be4eb594
-- title:
--   Plane Ev X: exists extend ne zero
-- statement:
--   The Plane Ev X construction uses the exists extend ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleHyperbolicPlaneSplit.lean#L28-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleHyperbolicPlaneSplit.lean#L28-L149

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_48.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDotProductRepresentationCompactCharacterLo
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_99.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGoodSchrodingerModel
import Definitions.hex_89.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisHermitian
import Definitions.hex_e6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxCoordinatesGoodModelStatement
import Definitions.hex_d0.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRestrictionExtendByZero
import Definitions.hex_9b.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroMemSchA
import Definitions.hex_df.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtendByZeroSchwartzBruhatMap
import Definitions.hex_c0.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLatticeImageOpen
import Definitions.hex_0c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeInvariantVectorLocalSupport
import Definitions.hex_a2.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacuumVectorIffLatticeEigen
import Definitions.hex_62.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionAdapted
import Definitions.hex_14.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeCoordinateInjectionDarboux
import Definitions.hex_31.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleHyperbolicPlaneSplit
import Theorems.hex_2f.hex_ba.Thm_GlobalTheory_AmpleLocal_Sc_extend
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped GlobalTheory.VacAny
noncomputable section
open GlobalTheory GlobalTheory.PlaneEvX

theorem GlobalTheory.PlaneEvX.exists_extend_ne_zero {F : Type} [Field F] [NumberField F] (v : Pl F) {κ₁ κ G : Type} [Fintype κ₁] [Fintype κ]
    [AddCommGroup G] (ψ₀ : AddChar (Fv F v) ℂ) (hc : Continuous ψ₀) (hne : ψ₀ ≠ 1)
    (ℓ : G →+ (κ → Fv F v) × (κ → Fv F v)) (Γ : AddSubgroup G)
    (hopen : IsOpen ((Γ.map ℓ : AddSubgroup ((κ → Fv F v) × (κ → Fv F v))) : Set ((κ → Fv F v) × (κ → Fv F v))))
    (hcpt : IsCompact ((Γ.map ℓ : AddSubgroup ((κ → Fv F v) × (κ → Fv F v))) : Set ((κ → Fv F v) × (κ → Fv F v))))
    (hdual : ∀ w : (κ → Fv F v) × (κ → Fv F v), (∀ γ ∈ Γ, ψ₀ ((ℓ γ).1 ⬝ᵥ w.2 - w.1 ⬝ᵥ (ℓ γ).2) = 1) → w ∈ Γ.map ℓ)
    (j : κ₁ → κ) (hj : Function.Injective j) (χ : G → ℂ) (φ : (κ → Fv F v) → ℂ) (hφ : φ ≠ 0)
    (hE : ∀ γ ∈ Γ, schr ψ₀ (ℓ γ) φ = χ γ • φ)
    (hχ : ∀ γ ∈ Γ, (ℓ γ).1 = 0 → (∀ k, (ℓ γ).2 (j k) = 0) → χ γ = 1) :
    ∃ y, φ (Function.extend j y 0) ≠ 0 := by sorry
