-- Prove2me | Theorems.hex_9f.hex_03.Thm_GlobalTheory_CompanionTheory_WeilSiegel_HypStep_Pure_inner_int
-- name    : GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Pure.inner_int
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:04:02.722718+00:00
-- url     : https://prove2.me/theorems/9f035103-7e0f-5fab-9c34-b5d4bb51a3df
-- title:
--   Pure: inner int
-- statement:
--   The Pure construction uses the inner int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerProductMeasureCovolumeOne.lean#L241-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/EulerProductMeasureCovolumeOne.lean#L241-L281

import Mathlib
import Definitions.hex_01.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCovolOne
import Definitions.hex_ed.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HyperbolicSumNondegenerateFrame
import Definitions.hex_ae.hex_be.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupProjections
import Definitions.hex_e5.hex_04.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_LatticeStableAlmostEverywhere
import Definitions.hex_3a.hex_27.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_InfiniteAdelesLocalRingTotallyRealStatement
import Definitions.hex_5c.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsLocalApproximateIdentity
import Definitions.hex_fe.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EulerProductMeasureCovolumeOne
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
open GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free GlobalTheory.CompanionTheory.WeilSiegel.HypStep
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSiegel GlobalTheory.CompanionTheory.WeilSiegel.HypStep GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Pure

theorem GlobalTheory.CompanionTheory.WeilSiegel.HypStep.Pure.inner_int {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E] {d M n : ℕ}
    (b : Module.Basis (Fin d) F E) (laminf : Measure (Ainf F))
    (lam : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fv F v))
    (dA : Measure (Fin 1 → Fin n → AF F ⊗[F] E)) (S : Finset (HeightOneSpectrum (𝓞 F)))
    (hE : ∀ (φinf : (Fin 1 → Fin n → Ainf F ⊗[F] E) → ℝ≥0∞)
      (φ : ∀ v : HeightOneSpectrum (𝓞 F), (Fin 1 → Fin n → Fv F v ⊗[F] E) → ℝ≥0∞),
      Measurable φinf → (∀ v, Measurable (φ v)) →
      ∫⁻ X, pureL b S φinf φ X ∂dA =
        ((1 : ℝ≥0) : ℝ≥0∞) * ((∫⁻ X, φinf X ∂(coordW (Ainf F) b laminf 1 n)) *
          ∏ v ∈ S, ∫⁻ X, φ v X ∂(coordW (Fv F v) b (lam v) 1 n)) *
          ENNReal.ofReal (∏' v : {v // v ∉ S}, (coordW (Fv F v.1) b (lam v.1) 1 n (latV b v.1)).toReal))
    (hmass : ∀ v, coordW (Fv F v) b (lam v) 1 n (latV b v) = 1)
    (hS : ∀ v, v ∉ S → ∀ k, (Algebra.TensorProduct.basis (Fv F v) b).repr (1 : Fv F v ⊗[F] E) k ∈
      v.adicCompletionIntegers F)
    (f : (Fin (n + 1) → Fin (M + 2) → Ainf F ⊗[F] E) → ℝ≥0∞)
    (fv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin (n + 1) → Fin (M + 2) → Fv F v ⊗[F] E) → ℝ≥0∞)
    (hf : Measurable f) (hfv : ∀ v, Measurable (fv v)) (Y : Fin n → Fin M → AF F ⊗[F] E) :
    ∫⁻ a, pureL b S f fv (consA a Y) ∂dA =
      pureL b S (fun Y' => ∫⁻ a, f (consA a Y') ∂(coordW (Ainf F) b laminf 1 n))
        (fun v Y' => ∫⁻ a, fv v (consA a Y') ∂(coordW (Fv F v) b (lam v) 1 n)) Y := by sorry
