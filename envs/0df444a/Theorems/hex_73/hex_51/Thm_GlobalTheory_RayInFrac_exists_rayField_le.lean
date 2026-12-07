-- Prove2me | Theorems.hex_73.hex_51.Thm_GlobalTheory_RayInFrac_exists_rayField_le
-- name    : GlobalTheory.RayInFrac.exists_rayField_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:55:04.142939+00:00
-- url     : https://prove2.me/theorems/73513f38-074f-59ee-9e94-be305c24444e
-- title:
--   Ray In Frac: exists ray Field le
-- statement:
--   The Ray In Frac construction uses the exists ray Field le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallCoeffFieldEmbeddingCompHostMap.lean#L275-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SmallCoeffFieldEmbeddingCompHostMap.lean#L275-L287

import Mathlib
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GoodSetupCountEqZeroOffBadPlaces
import Definitions.hex_3c.hex_30.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_RationalRayLevels
import Definitions.hex_cc.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RangeLeRangeOfIsUnramifiedAt
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_f7.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsApplyEqOfNormal
import Definitions.hex_a5.hex_8d.Def_Formalism_LocalToGlobal_ProjectiveLattices_ExistsParameterConditions
import Definitions.hex_a0.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RayClassFieldInfModulusEqSupStatement
import Definitions.hex_c3.hex_19.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnramifiedAtOfIsUnramifiedInGaloisExtensionStatement
import Definitions.hex_7e.hex_82.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPrimitiveRootInRayClassFieldNatModulusStatement
import Definitions.hex_d8.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGaloisRatComplexImageRayClassFieldStatement
import Definitions.hex_fe.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HostImagQuadraticIsGaloisUnitsPmOneStatement
import Definitions.hex_d4.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SmallCoeffFieldEmbeddingCompHostMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain Formalism.BasicNotions GlobalTheory.SeriesTie GlobalTheory.FieldSize
open Formalism.L2.Host (embLL0)
open GlobalTheory GlobalTheory.RayInFrac

theorem GlobalTheory.RayInFrac.exists_rayField_le (D : D7) (ρ : Setup D.ntw) (hρ : ρ.Good) (i : D.ntw.Tw) (b : Bool)
    (hRF : GlobalTheory.NT.RayField)
    (hray : GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels.RayIn D (D.host.g 0 * D.host.g 1 * D.host.pde * D.host.pde') (embLL0 D).fieldRange)
    (m N : ℕ) (hm : D.host.g 0 * D.host.g 1 ∣ m) (hm' : m ∣ D.host.g 0 * D.host.g 1 * D.host.pde * D.host.pde')
    (hN : N ≠ 0) (hNl : N.Coprime (D.ntw.l i)) :
    (∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ (IsGalois ℚ D.LL0 → IsGalois ℚ L) ∧
      (embLL0 D).fieldRange ≤ L.toSubfield ∧ L.toSubfield ≤ (ρ.e i b).fieldRange ∧
      GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels.RayIn D (m * N) L.toSubfield ∧ ∀ z : ℂ, z ^ (m * N) = 1 → z ∈ L) ∧
    ∀ k : ℕ, ∃ L : IntermediateField ℚ ℂ, FiniteDimensional ℚ L ∧ (IsGalois ℚ D.LL0 → IsGalois ℚ L) ∧
      (embLL0 D).fieldRange ≤ L.toSubfield ∧ L.toSubfield ≤ (ρ.ek i b k).fieldRange ∧
      GlobalTheory.IndefiniteRowSideFullHecke.RationalRayLevels.RayIn D (m * N) L.toSubfield ∧ (∀ z : ℂ, z ^ (m * N) = 1 → z ∈ L) ∧
      ∀ z : ℂ, z ^ (D.ntw.l i ^ k) = 1 → z ∈ L := by sorry
