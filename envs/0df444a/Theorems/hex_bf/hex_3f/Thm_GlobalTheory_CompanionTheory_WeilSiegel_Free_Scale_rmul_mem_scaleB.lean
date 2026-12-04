-- Prove2me | Theorems.hex_bf.hex_3f.Thm_GlobalTheory_CompanionTheory_WeilSiegel_Free_Scale_rmul_mem_scaleB
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale.rmul_mem_scaleB
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:53:14.335512+00:00
-- url     : https://prove2.me/theorems/bf3fa0c4-b484-55bd-9991-dca4338077c5
-- title:
--   Scale: rmul mem scale B
-- statement:
--   The Scale construction uses the rmul mem scale B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilFreeOfCongruentMatrix.lean#L258-L280
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SiegelWeilFreeOfCongruentMatrix.lean#L258-L280

import Mathlib
import Definitions.hex_26.hex_e2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HypOneZeroZero
import Definitions.hex_9f.hex_47.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentTarget
import Definitions.hex_08.hex_bc.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FibreFamilySmul
import Definitions.hex_7e.hex_fa.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_EqZeroOfSetIntegral
import Definitions.hex_dd.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerOrbitVolume_TensAll
import Definitions.hex_4f.hex_07.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SiegelWeilFreeOfCongruentMatrix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_ed.hex_f2.Thm_GroundTheory_Automorphic_IsCongr_map
import Theorems.hex_e0.hex_84.Thm_GroundTheory_Automorphic_IsHermitianFor_map
import Theorems.hex_0c.hex_1c.Thm_GroundTheory_Automorphic_SqNorm_map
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.CompanionTheory.WeilSiegel.Free.Scale.rmul_mem_scaleB {d M n : ℕ} (b : Module.Basis (Fin d) F E) (c : F) (hc : c ≠ 0)
    (G : Matrix (Fin n) (Fin n) E) (v : HeightOneSpectrum (𝓞 F))
    (hden : ∀ (i j : Fin n) (k l : Fin d),
      algebraMap F (Fv F v) (c * b.repr (b k * G i j) l) ∈ v.adicCompletionIntegers F)
    {X : Fin n → Fin M → Fv F v ⊗[F] E} (hX : X ∈ latV b v) :
    rmul (Fv F v) X (G.map (inclR (Fv F v))) ∈ latV (scaleB b c hc) v := by sorry
