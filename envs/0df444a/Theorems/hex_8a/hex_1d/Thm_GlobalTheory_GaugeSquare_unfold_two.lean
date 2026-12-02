-- Prove2me | Theorems.hex_8a.hex_1d.Thm_GlobalTheory_GaugeSquare_unfold_two
-- name    : GlobalTheory.GaugeSquare.unfold_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:39:46.168943+00:00
-- url     : https://prove2.me/theorems/8a1d78de-67fe-535b-982d-82dc94a95f50
-- title:
--   Gauge Square: unfold two
-- statement:
--   The Gauge Square construction uses the unfold two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerMeasureIndependentOfPath.lean#L344-L401
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerMeasureIndependentOfPath.lean#L344-L401

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSection
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonzStatement
import Definitions.hex_ae.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueStdHermitianFibreProductOfRankGeThreStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureOrthogonalBasesPlaneCompareStatement
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueUnitaryTwoStepPairMeasureStatement
import Definitions.hex_6d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerMeasureIndependentOfPath
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.GaugeSquare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E}

theorem GlobalTheory.GaugeSquare.unfold_two [FiniteDimensional F E] {d : ℕ} {bb : Module.Basis (Fin d) F E} {s : StdMeas bb}
    {M : ℕ} {J : Matrix (Fin (M + 1 + 1)) (Fin (M + 1 + 1)) E} {x : Fin 1 → Fin (M + 1 + 1) → E}
    {a : F} {B : Matrix (Fin (M + 1 + 1)) (Fin (M + 1)) E} {J₁ : Matrix (Fin (M + 1)) (Fin (M + 1)) E}
    {y : Fin 1 → Fin (M + 1) → E} {b : F} {C : Matrix (Fin (M + 1)) (Fin M) E}
    {J₀ : Matrix (Fin M) (Fin M) E} (h₁ : StepData σ J x a B J₁)
    {e : Hstab (AF F) σ J x ≃* HA (AF F) σ J₁} {e' : Hstab (AF F) σ J₁ y ≃* HA (AF F) σ J₀}
    (he : ∀ g : Hstab (AF F) σ J x, FrameRelR (AF F) σ J J₁ B (g : HA (AF F) σ J) (e g))
    (he' : ∀ g : Hstab (AF F) σ J₁ y, FrameRelR (AF F) σ J₁ J₀ C (g : HA (AF F) σ J₁) (e' g))
    (ce : Continuous e.symm) (ce' : Continuous e'.symm)
    {μ₀ : Measure (HA (AF F) σ J₀)} [μ₀.IsHaarMeasure] {μ₁ : Measure (HA (AF F) σ J₁)}
    {τ : Measure (HA (AF F) σ J)}
    (r' : StepRel s σ J₁ y b C J₀ μ₁ μ₀) (r : StepRel s σ J x a B J₁ τ μ₁)
    {ν : Measure (Fin 1 → Fin (M + 1 + 1) → AF F ⊗[F] E)}
    {ν' : Measure (Fin 1 → Fin (M + 1) → AF F ⊗[F] E)}
    (hν : IsStdX s σ J a ν) (hν' : IsStdX s σ J₁ b ν')
    (oν : OnOrbit (AF F) σ J x ν) (oν' : OnOrbit (AF F) σ J₁ y ν')
    {N : Measure (Fin 2 → Fin (M + 1 + 1) → AF F ⊗[F] E)} (hN : TwoStep (AF F) σ J x B ν ν' N)
    {f : HA (AF F) σ J → ℝ≥0∞} (hf : Measurable f)
    {t : (Fin 2 → Fin (M + 1 + 1) → AF F ⊗[F] E) → HA (AF F) σ J} (ht : Measurable t)
    (hs : ∀ Y, (∃ g : HA (AF F) σ J, g • ratTup (F := F) (AF F) ![x 0, B *ᵥ y 0] = Y) →
      t Y • ratTup (F := F) (AF F) ![x 0, B *ᵥ y 0] = Y) :
    ∫⁻ g, f g ∂τ = ∫⁻ X, ∫⁻ h, f (t X * emb (AF F) e e' h) ∂μ₀ ∂N := by sorry
