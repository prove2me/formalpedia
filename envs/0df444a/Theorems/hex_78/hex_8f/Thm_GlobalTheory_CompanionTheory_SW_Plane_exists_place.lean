-- Prove2me | Theorems.hex_78.hex_8f.Thm_GlobalTheory_CompanionTheory_SW_Plane_exists_place
-- name    : GlobalTheory.CompanionTheory.SW.Plane.exists_place
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:11:29.997585+00:00
-- url     : https://prove2.me/theorems/788fd485-9113-58c4-97c5-8c493167598d
-- title:
--   Plane: exists place
-- statement:
--   The Plane construction uses the exists place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SwMeasPlaneOfNotRepresented.lean#L126-L210
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SwMeasPlaneOfNotRepresented.lean#L126-L210

import Mathlib
import Definitions.hex_1b.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalDensitiesHermitianRepresentation
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_dc.hex_5d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_NDDefs
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_47.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NonrepresentedSignatureObstruction
import Definitions.hex_e2.hex_77.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureAddBlockAnisotropic
import Definitions.hex_56.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_EulerProductMeasureZero
import Definitions.hex_fd.hex_6f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalDensitiesBoundedAlmostAll
import Definitions.hex_72.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_LandherrAndLandherrSt
import Definitions.hex_fd.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SwMeasPlaneOfNotRepresented
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Plane
open Matrix GlobalTheory.CompanionTheory.WeilSiegel.NoFrame.Hasse
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.SW.Plane.exists_place {σ : E →ₐ[F] E} (hCM : IsCMExt F E σ) (J : Matrix (Fin 2) (Fin 2) E)
    (hJ : IsHermND σ J) (t : F) (ht : t ≠ 0) (hne : ∀ x : Fin 2 → E, hE σ J x x ≠ algebraMap F E t) :
    ∃ (τ : E →+* ℂ) (c : ℝ), c ≠ 0 ∧ τ (algebraMap F E t) = c ∧
      ∀ w : Fin 2 → ℂ, c * (star w ⬝ᵥ (J.map τ *ᵥ w)).re ≤ 0 := by sorry
