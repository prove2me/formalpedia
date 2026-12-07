-- Prove2me | Theorems.hex_d5.hex_19.Thm_GlobalTheory_CompactOpenLattice_form_eq_loc
-- name    : GlobalTheory.CompactOpenLattice.form_eq_loc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:59:54.126253+00:00
-- url     : https://prove2.me/theorems/d5191de2-0301-57ec-8556-e9a7f01eaf6d
-- title:
--   Compact Open Lattice: form eq loc
-- statement:
--   The Compact Open Lattice construction uses the form eq loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntertwinerUniqueScalar.lean#L284-L341
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalIntertwinerUniqueScalar.lean#L284-L341

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_2c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveHomogeneousOperatorLinear
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_48.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLinearOperatorL2Isometry
import Definitions.hex_bd.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalar
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_ac.Thm_GlobalTheory_Grow_IsQuotIntL1_conj
import Theorems.hex_3a.hex_81.Thm_GlobalTheory_Grow_RapidDec_conj
import Theorems.hex_87.hex_89.Thm_GlobalTheory_IdemModTwo_SplitAt_conj
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d8.hex_24.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_conj
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_94.hex_86.Thm_ReciprocityTheory_L2DbarEstimates_Ck_conj
import Theorems.hex_4a.hex_ec.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompactOpenLattice
open Filter Topology GlobalTheory.SchurLin ComplexConjugate
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Invertible (2 : K)] {κ : Type} [Fintype κ]

theorem GlobalTheory.CompactOpenLattice.form_eq_loc (ψ : AddChar K ℂ) (hψc : Continuous ψ) {x₀ : K} (hx₀ : ψ x₀ ≠ 1)
    (R : ((κ → K) → ℂ) →ₗ[ℂ] (κ → K) → ℂ) (A : (κ → K) × (κ → K) → (κ → K) × (κ → K))
    (hR : ∀ φ ∈ SB (κ → K), R φ ∈ SB (κ → K))
    (hRA : ∀ w, ∀ φ ∈ SB (κ → K), R (schr ψ w φ) = schr ψ (A w) (R φ))
    (μ : @Measure (κ → K) (borel _)) (hμ : @Measure.IsAddHaarMeasure _ _ _ (borel _) μ)
    {t : K} (ht : t ≠ 0) {f g : (κ → K) → ℂ} (hf : f ∈ SB (κ → K)) (hg : g ∈ SB (κ → K))
    (hfi : ∀ Y, ∀ u ∈ vlat ψ t, f (Y + u) = f Y) (hgi : ∀ Y, ∀ u ∈ vlat ψ t, g (Y + u) = g Y)
    (S : Finset ((κ → K) ⧸ vlat (κ := κ) ψ t))
    (hSf : ∀ Y, f Y ≠ 0 → (QuotientAddGroup.mk Y : (κ → K) ⧸ vlat (κ := κ) ψ t) ∈ S)
    (hSg : ∀ Y, g Y ≠ 0 → (QuotientAddGroup.mk Y : (κ → K) ⧸ vlat (κ := κ) ψ t) ∈ S) :
    @integral _ ℂ _ _ (borel _) μ (fun x => R f x * conj (R g x)) =
      @integral _ ℂ _ _ (borel _) μ (fun x =>
        R (((vlat (κ := κ) ψ t : AddSubgroup (κ → K)) : Set (κ → K)).indicator 1) x *
          conj (R (((vlat (κ := κ) ψ t : AddSubgroup (κ → K)) : Set (κ → K)).indicator 1) x)) *
        ∑ q ∈ S, f q.out * conj (g q.out) := by sorry
