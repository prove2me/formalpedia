-- Prove2me | Theorems.hex_5a.hex_0f.Thm_GlobalTheory_CompanionTheory_SW_StageF_Unfold1F_chi_eq_zero_F
-- name    : GlobalTheory.CompanionTheory.SW.StageF.Unfold1F.chi_eq_zero_F
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T12:55:10.739423+00:00
-- url     : https://prove2.me/theorems/5a0f5894-e866-5ed9-9d6e-f878eb4df938
-- title:
--   Unfold1 F: chi eq zero F
-- statement:
--   The Unfold1 F construction uses the chi eq zero F property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FibreMeasureExtensionCompatible.lean#L61-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FibreMeasureExtensionCompatible.lean#L61-L75

import Mathlib
import Definitions.hex_df.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureData
import Definitions.hex_d4.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearlyIndependentFramesOpenStatement
import Definitions.hex_0b.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentExtendByUnitVectorStatement
import Definitions.hex_ee.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentUnitaryActionIffStatement
import Definitions.hex_1b.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactFreeSetProjectsCompactStatement
import Definitions.hex_ad.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreIntegralContinuousInParameterStatement
import Definitions.hex_f8.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFibreMeasureOrthogonalSumStatement
import Definitions.hex_09.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFibreMeasureExtensionByOneStatement
import Definitions.hex_79.hex_5c.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_GramFiberConsProductUnfold
import Definitions.hex_25.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FibreMeasureExtensionCompatible
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.PiLocalization₂ GlobalTheory.CompanionTheory.SW.StageF GlobalTheory.CompanionTheory.WeilSiegel.Frame GlobalTheory.CompanionTheory.WeilSiegel.Free NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.StageF GlobalTheory.CompanionTheory.SW.StageF.Unfold1F
open GlobalTheory.CompanionTheory.SW.PiLocalization₂.Unfold1
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {M : ℕ} {J : Matrix (Fin M) (Fin M) E} {t : F} {n : ℕ}
  {R : Type} [CommRing R] [Algebra F R] [TopologicalSpace R] [MeasurableSpace R] [BorelSpace R]
  {d : ℕ} {b : Module.Basis (Fin d) F E} {lam : Measure R}
  {m₁ : HermR R σ 1 → Measure (Fin 1 → Fin (M + 1) → R ⊗[F] E)}
  {m' : HermR R σ n → Measure (Fin n → Fin M → R ⊗[F] E)}
  {s : (Fin 1 → Fin (M + 1) → R ⊗[F] E) → HA R σ (blockOne (algebraMap F E t) J)}
  {B₀ : Set R} {a : R → Rˣ} {κ₁ cm : Rˣ → ℝ≥0}

theorem GlobalTheory.CompanionTheory.SW.StageF.Unfold1F.chi_eq_zero_F
    (φ : (Fin (n + 1) → Fin (M + 1) → R ⊗[F] E) → ℝ≥0∞)
    {y : Fin 1 → Fin (M + 1) → R ⊗[F] E}
    (hy : s0 R (gramR R σ (blockOne (algebraMap F E t) J) y) ∉ B₀) :
    chi σ J t s a b lam ((UsetF σ J t B₀ : Set (Fin (n + 1) → Fin (M + 1) → R ⊗[F] E)).indicator φ) y = 0 := by sorry
