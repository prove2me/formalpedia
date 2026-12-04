-- Prove2me | Theorems.hex_4d.hex_8a.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypMass_StageVal_box_mass
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypMass.StageVal.box_mass
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T16:22:17.462989+00:00
-- url     : https://prove2.me/theorems/4d8a19f3-cf98-536b-b58c-eade2238238d
-- title:
--   Stage Val: box mass
-- statement:
--   The Stage Val construction uses the box mass property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalUnitScalingLatticeMeasure.lean#L189-L213
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LocalUnitScalingLatticeMeasure.lean#L189-L213

import Mathlib
import Definitions.hex_40.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsContent
import Definitions.hex_53.hex_c4.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LocalLatticeCompactOpenUnitVolumeStatement
import Definitions.hex_82.hex_08.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleHaarEqProductLocalMeasures
import Definitions.hex_b0.hex_9a.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_CompletionIsLocalRing
import Definitions.hex_3b.hex_30.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRing
import Definitions.hex_5a.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalUnitScalingLatticeMeasure
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypMass
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypMass GlobalTheory.CompanionTheory.WeilSiegel.HypMass.StageVal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypMass.StageVal.box_mass (σ : E →ₐ[F] E) (hσ : IsCMExt F E σ) {d : ℕ} (n : ℕ) (b : Module.Basis (Fin d) F E)
    (v : HeightOneSpectrum (𝓞 F)) (lam : Measure (Fv F v)) (hlam : IsStdV v lam)
    (c : Fv F v ⊗[F] E) (a : ℝ≥0)
    (hmap : (coordK (Fv F v) b lam).map (fun x => c * x) = a • coordK (Fv F v) b lam) :
    MeasurableSet {x : Fin 1 → Fin n → Fv F v ⊗[F] E | ∀ j, c * x 0 j ∈ intK b v} ∧
      coordW (Fv F v) b lam 1 n {x | ∀ j, c * x 0 j ∈ intK b v} = (a : ℝ≥0∞) ^ n := by sorry
